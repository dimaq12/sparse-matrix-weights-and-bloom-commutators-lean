import Mathlib

/-!
# Finite filtrations and averages

A finite nested sequence of partitions of a finite set, the averages over its cells with respect
to a positive weight, and the elementary identities they satisfy.
-/

open Finset

namespace SparseMatrixBloom

/-- A finite nested sequence of partitions of `X`: two points lie in the same cell of level `k`
when they have the same label `code k`.  Level `0` is trivial and level `depth` separates points. -/
structure Filt (X : Type*) where
  code : ℕ → X → X
  depth : ℕ
  nested : ∀ k x y, code (k + 1) x = code (k + 1) y → code k x = code k y
  sep : ∀ x y, code depth x = code depth y → x = y
  top : ∀ x y, code 0 x = code 0 y

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X)

/-- Functions which are constant on the cells of level `k`. -/
def Meas {α : Type*} (k : ℕ) (h : X → α) : Prop := ∀ x y, F.code k x = F.code k y → h x = h y

omit [Fintype X] [DecidableEq X] in
theorem nested_le {j k : ℕ} (hjk : j ≤ k) {x y : X} (h : F.code k x = F.code k y) :
    F.code j x = F.code j y := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (F.nested n x y h)

omit [Fintype X] [DecidableEq X] in
theorem Meas.mono {α : Type*} {j k : ℕ} (hjk : j ≤ k) {h : X → α} (hh : Meas F j h) :
    Meas F k h := fun x y hxy => hh x y (nested_le F hjk hxy)

/-- The sum of `g` over the cell of level `k` containing `x`. -/
def csum (k : ℕ) (g : X → ℝ) (x : X) : ℝ := ∑ y, if F.code k y = F.code k x then g y else 0

/-- The average of `f` over the cell of level `k` containing `x`, for the measure `σ`. -/
noncomputable def avg (σ : X → ℝ) (k : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  csum F k (fun y => σ y * f y) x / csum F k σ x

theorem csum_meas (k : ℕ) (g : X → ℝ) : Meas F k (csum F k g) := fun x y h => by
  simp only [csum, h]

theorem csum_comm (k : ℕ) (a b : X → ℝ) :
    ∑ x, a x * csum F k b x = ∑ x, csum F k a x * b x := by
  simp only [csum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : F.code k y = F.code k x
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; simp

theorem csum_mul_meas {k : ℕ} {a : X → ℝ} (ha : Meas F k a) (b : X → ℝ) (x : X) :
    csum F k (fun y => b y * a y) x = csum F k b x * a x := by
  simp only [csum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : F.code k y = F.code k x
  · rw [ite_eq_left h, ite_eq_left h, ha y x h]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

theorem csum_pos {σ : X → ℝ} (hσ : ∀ x, 0 < σ x) (k : ℕ) (x : X) : 0 < csum F k σ x := by
  refine Finset.sum_pos' (fun y _ => ?_) ⟨x, Finset.mem_univ x, by simpa using hσ x⟩
  split_ifs
  · exact (hσ y).le
  · exact le_rfl

theorem csum_mono {k : ℕ} {f g : X → ℝ} {x : X}
    (h : ∀ y, F.code k y = F.code k x → f y ≤ g y) : csum F k f x ≤ csum F k g x := by
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hy
  · exact h y hy
  · exact le_rfl

theorem avg_meas (σ : X → ℝ) (k : ℕ) (f : X → ℝ) : Meas F k (avg F σ k f) := fun x y h => by
  simp only [avg, csum_meas F k _ x y h]

section
variable {σ : X → ℝ}

theorem avg_mono (hσ : ∀ x, 0 < σ x) {k : ℕ} {f g : X → ℝ} {x : X}
    (h : ∀ y, F.code k y = F.code k x → f y ≤ g y) : avg F σ k f x ≤ avg F σ k g x :=
  div_le_div_of_nonneg_right
    (csum_mono F fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hσ y).le) (csum_pos F hσ k x).le

theorem avg_congr {k : ℕ} {f g : X → ℝ} {x : X}
    (h : ∀ y, F.code k y = F.code k x → f y = g y) : avg F σ k f x = avg F σ k g x := by
  unfold avg csum
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · simp only [h y hy]
  · rfl

theorem avg_mul_meas {k : ℕ} {a : X → ℝ} (ha : Meas F k a) (f : X → ℝ) (x : X) :
    avg F σ k (fun y => f y * a y) x = avg F σ k f x * a x := by
  unfold avg
  rw [div_mul_eq_mul_div, ← csum_mul_meas F ha]
  simp only [mul_assoc]

theorem avg_const (hσ : ∀ x, 0 < σ x) (k : ℕ) (c : ℝ) (x : X) :
    avg F σ k (fun _ => c) x = c := by
  unfold avg
  rw [csum_mul_meas F (fun _ _ _ => rfl : Meas F k fun _ : X => c),
    mul_div_cancel_left₀ _ (csum_pos F hσ k x).ne']

theorem avg_of_meas (hσ : ∀ x, 0 < σ x) {k : ℕ} {a : X → ℝ} (ha : Meas F k a) (x : X) :
    avg F σ k a x = a x := by
  have := avg_mul_meas F (σ := σ) ha (fun _ => 1) x
  rw [avg_const F hσ, one_mul] at this
  simpa using this

theorem avg_nonneg (hσ : ∀ x, 0 < σ x) {k : ℕ} {f : X → ℝ} {x : X}
    (h : ∀ y, F.code k y = F.code k x → 0 ≤ f y) : 0 ≤ avg F σ k f x := by
  rw [← avg_const F hσ k 0 x]; exact avg_mono F hσ h

theorem avg_pos (hσ : ∀ x, 0 < σ x) {k : ℕ} {f : X → ℝ} {x : X} (h : ∀ y, 0 ≤ f y)
    {z : X} (hz : F.code k z = F.code k x) (hf : 0 < f z) : 0 < avg F σ k f x := by
  refine div_pos (Finset.sum_pos' (fun y _ => ?_) ⟨z, Finset.mem_univ z, ?_⟩) (csum_pos F hσ k x)
  · split_ifs
    · exact mul_nonneg (hσ y).le (h y)
    · exact le_rfl
  · rw [ite_eq_left hz]; exact mul_pos (hσ z) hf

theorem avg_add (k : ℕ) (f g : X → ℝ) (x : X) :
    avg F σ k (fun y => f y + g y) x = avg F σ k f x + avg F σ k g x := by
  unfold avg
  rw [← add_div]; congr 1
  unfold csum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem avg_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → X → ℝ) (x : X) :
    avg F σ k (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, avg F σ k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg, csum]
  | insert a s ha ih => simp only [Finset.sum_insert ha, avg_add, ih]

theorem avg_smul (k : ℕ) (c : ℝ) (f : X → ℝ) (x : X) :
    avg F σ k (fun y => c * f y) x = c * avg F σ k f x := by
  have := avg_mul_meas F (σ := σ) (fun _ _ _ => rfl : Meas F k fun _ : X => c) f x
  simp only [mul_comm c]; exact this

/-- At the last level averaging does nothing. -/
theorem avg_depth (hσ : ∀ x, 0 < σ x) (f : X → ℝ) (x : X) : avg F σ F.depth f x = f x :=
  avg_of_meas F hσ (fun x y h => by rw [F.sep x y h]) x

/-- Averages are self-adjoint against functions constant on cells. -/
theorem sum_avg (hσ : ∀ x, 0 < σ x) {k : ℕ} {h : X → ℝ} (hh : Meas F k h) (f : X → ℝ) :
    ∑ x, σ x * (h x * avg F σ k f x) = ∑ x, σ x * (h x * f x) := by
  have h1 : ∀ x, σ x * (h x * avg F σ k f x) =
      (σ x * (h x / csum F k σ x)) * csum F k (fun y => σ y * f y) x := fun x => by
    unfold avg; ring
  simp only [h1]
  rw [csum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : Meas F k fun x => h x / csum F k σ x := fun x y hxy => by
    simp only [hh x y hxy, csum_meas F k σ x y hxy]
  rw [csum_mul_meas F h2, mul_div_cancel₀ _ (csum_pos F hσ k x).ne']
  ring

/-- An inequality between sums against all nonnegative functions constant on cells is an
inequality between averages. -/
theorem avg_le_of_sum (hσ : ∀ x, 0 < σ x) {k : ℕ} {a b : X → ℝ}
    (H : ∀ h : X → ℝ, (∀ x, 0 ≤ h x) → Meas F k h →
      ∑ x, σ x * (h x * a x) ≤ ∑ x, σ x * (h x * b x)) (z : X) :
    avg F σ k a z ≤ avg F σ k b z := by
  refine div_le_div_of_nonneg_right ?_ (csum_pos F hσ k z).le
  have := H (fun x => if F.code k x = F.code k z then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun x y hxy => by simp only [hxy])
  unfold csum
  simpa only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero] using this

/-- The weights representing an average as a finite sum. -/
noncomputable def cellWeight (σ : X → ℝ) (k : ℕ) (x y : X) : ℝ :=
  if F.code k y = F.code k x then σ y / csum F k σ x else 0

theorem cellWeight_nonneg (hσ : ∀ x, 0 < σ x) (k : ℕ) (x y : X) : 0 ≤ cellWeight F σ k x y := by
  unfold cellWeight
  split_ifs
  · exact div_nonneg (hσ y).le (csum_pos F hσ k x).le
  · exact le_rfl

theorem avg_eq_sum (k : ℕ) (f : X → ℝ) (x : X) :
    avg F σ k f x = ∑ y, cellWeight F σ k x y * f y := by
  unfold avg cellWeight
  rw [show csum F k (fun y => σ y * f y) x =
    ∑ y, if F.code k y = F.code k x then σ y * f y else 0 from rfl, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

end

/-- Hölder's inequality for finite sums with nonnegative weights. -/
theorem sum_holder {ι : Type*} (s : Finset ι) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w f g : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, w i * (f i * g i) ≤
      (∑ i ∈ s, w i * f i ^ p) ^ (1 / p) * (∑ i ∈ s, w i * g i ^ q) ^ (1 / q) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq (f := fun i => w i ^ (1 / p) * f i)
    (g := fun i => w i ^ (1 / q) * g i)
    (fun i hi => mul_nonneg (Real.rpow_nonneg (hw i hi) _) (hf i hi))
    (fun i hi => mul_nonneg (Real.rpow_nonneg (hw i hi) _) (hg i hi))
  have e1 : ∀ i ∈ s, w i ^ (1 / p) * f i * (w i ^ (1 / q) * g i) = w i * (f i * g i) := by
    intro i hi
    have : w i ^ (1 / p) * w i ^ (1 / q) = w i := by
      rw [← Real.rpow_add_of_nonneg (hw i hi) hpq.one_div_nonneg hpq.symm.one_div_nonneg,
        one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    linear_combination (f i * g i) * this
  have e2 : ∀ i ∈ s, (w i ^ (1 / p) * f i) ^ p = w i * f i ^ p := fun i hi => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (hf i hi), ← Real.rpow_mul (hw i hi),
      one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have e3 : ∀ i ∈ s, (w i ^ (1 / q) * g i) ^ q = w i * g i ^ q := fun i hi => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (hg i hi), ← Real.rpow_mul (hw i hi),
      one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h

/-- Hölder's inequality for averages. -/
theorem avg_holder {σ : X → ℝ} (hσ : ∀ x, 0 < σ x) {p q : ℝ} (hpq : p.HolderConjugate q) (k : ℕ)
    {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : X) :
    avg F σ k (fun y => f y * g y) x ≤
      avg F σ k (fun y => f y ^ p) x ^ (1 / p) * avg F σ k (fun y => g y ^ q) x ^ (1 / q) := by
  simp only [avg_eq_sum]
  exact sum_holder _ hpq (fun y _ => cellWeight_nonneg F hσ k x y) (fun y _ => hf y)
    fun y _ => hg y

/-- The measure of a cell is at most `D` times the measure of each of its children. -/
def Doubling (σ : X → ℝ) (D : ℝ) : Prop :=
  ∀ k < F.depth, ∀ x, csum F k σ x ≤ D * csum F (k + 1) σ x

theorem avg_succ_le {σ : X → ℝ} (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD : Doubling F σ D) {k : ℕ}
    (hk : k < F.depth) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    avg F σ (k + 1) f x ≤ D * avg F σ k f x := by
  have h0 := csum_pos F hσ k x
  have h1 := csum_pos F hσ (k + 1) x
  have h2 : csum F (k + 1) (fun y => σ y * f y) x ≤ csum F k (fun y => σ y * f y) x := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : F.code (k + 1) y = F.code (k + 1) x
    · rw [ite_eq_left hy, ite_eq_left (F.nested k y x hy)]
    · rw [ite_eq_right hy]
      split_ifs
      · exact mul_nonneg (hσ y).le (hf y)
      · exact le_rfl
  have h3 : 0 ≤ csum F k (fun y => σ y * f y) x := by
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact mul_nonneg (hσ y).le (hf y)
    · exact le_rfl
  unfold avg
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h0]
  calc _ ≤ csum F k (fun y => σ y * f y) x * csum F k σ x := by gcongr
    _ ≤ csum F k (fun y => σ y * f y) x * (D * csum F (k + 1) σ x) := by
        gcongr; exact hD k hk x
    _ = _ := by ring

theorem Doubling.one_le {σ : X → ℝ} (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD : Doubling F σ D)
    (hF : 0 < F.depth) (x : X) : 1 ≤ D := by
  have := avg_succ_le F hσ hD hF (f := fun _ => 1) (fun _ => zero_le_one) x
  simpa [avg_const F hσ] using this

end SparseMatrixBloom
