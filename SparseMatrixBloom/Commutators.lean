import SparseMatrixBloom.ScalarWeights

/-!
# Iterated commutators

Domination of iterated commutators by sparse forms, and two-weight bounds of Bloom type.
-/

open Finset

namespace SparseMatrixBloom

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}

/-- The iterated commutator form of order `m` with symbol `b`. -/
def cform (L : X → X → ℂ) (b : X → ℝ) (m : ℕ) (f g : X → ℂ) : ℂ :=
  ∑ x, ∑ y, L x y * (((b y - b x : ℝ) : ℂ) ^ m * (f x * g y))

/-- The oscillation of `b` on the cells of level `k`. -/
noncomputable def osc (σ : X → ℝ) (b : X → ℝ) (k : ℕ) (x : X) : ℝ := |b x - avg F σ k b x|

/-- **Sparse domination of iterated commutators.** -/
theorem cform_sparse (hσ : ∀ x, 0 < σ x) {L : X → X → ℂ} {t C Λ : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ) (hL : LocalSparse F σ L t C Λ) (b : X → ℝ) (m : ℕ) (f g : X → ℂ) :
    ∃ S : ℕ → X → Prop, Carleson F σ S 2 ∧
      ‖cform L b m f g‖ ≤ 64 * ((m : ℝ) + 1) ^ 2 * C * Λ *
        ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x * ∑ i ∈ range (m + 1), (m.choose i : ℝ) *
          (pavg F σ t k (fun y => osc F σ b k y ^ i * ‖f y‖) x *
            pavg F σ t k (fun y => osc F σ b k y ^ (m - i) * ‖g y‖) x)) := by
  have ho : ∀ k x, 0 ≤ osc F σ b k x := fun _ _ => abs_nonneg _
  have hno : ∀ k x, ‖((b x - avg F σ k b x : ℝ) : ℂ)‖ = osc F σ b k x := fun k x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; rfl
  obtain ⟨S, hS, h⟩ := kernel_domination F hσ ht hC hΛ hL (J := Fin (m + 1)) (I := Fin (m + 1))
    (fun i k x => (-((b x - avg F σ k b x : ℝ) : ℂ)) ^ (i : ℕ) * f x)
    (fun i k y => (m.choose i : ℂ) * (((b y - avg F σ k b y : ℝ) : ℂ) ^ (m - i) * g y))
    (fun x y => ((b y - b x : ℝ) : ℂ) ^ m * (f x * g y))
    (fun k _ x y hxy => by
      have e : ((b y - b x : ℝ) : ℂ) =
          -((b x - avg F σ k b x : ℝ) : ℂ) + ((b y - avg F σ k b y : ℝ) : ℂ) := by
        rw [avg_meas F σ k b x y hxy]; push_cast; ring
      rw [e, add_pow, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
        (fun i => (-((b x - avg F σ k b x : ℝ) : ℂ)) ^ i *
          ((b y - avg F σ k b y : ℝ) : ℂ) ^ (m - i) * (m.choose i : ℂ) * (f x * g y)) (m + 1)]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun i k x => osc F σ b k x ^ (i : ℕ) * ‖f x‖)
    (fun i k y => (m.choose i : ℝ) * (osc F σ b k y ^ (m - i) * ‖g y‖)) id
    (fun i k x => by rw [norm_mul, norm_pow, norm_neg, hno]; exact le_rfl)
    (fun i k x => by
      rw [norm_mul, norm_mul, norm_pow, hno, Complex.norm_natCast]; exact le_rfl)
    (fun i k x => mul_nonneg (pow_nonneg (ho k x) _) (norm_nonneg _))
    fun i k x => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (ho k x) _) (norm_nonneg _))
  refine ⟨S, hS, h.trans (le_of_eq ?_)⟩
  rw [Fintype.card_fin]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun i => (m.choose i : ℝ) *
    (pavg F σ t k (fun y => osc F σ b k y ^ i * ‖f y‖) x *
      pavg F σ t k (fun y => osc F σ b k y ^ (m - i) * ‖g y‖) x)) (m + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [id, pavg_smul F hσ (by linarith) (Nat.cast_nonneg _)
    fun y => mul_nonneg (pow_nonneg (ho k y) _) (norm_nonneg _)]
  ring

/-- The mean oscillation of `b` on every cell is at most `B` times the mean of `η`. -/
def BloomBMO (σ η b : X → ℝ) (B : ℝ) : Prop :=
  ∀ k ≤ F.depth, ∀ x, avg F σ k (osc F σ b k) x ≤ B * avg F σ k η x

/-- The part of the sparse operator below level `k`. -/
noncomputable def tail (σ : X → ℝ) (S : ℕ → X → Prop) (η : X → ℝ) (k : ℕ) (x : X) : ℝ :=
  ∑ l ∈ Ico k (F.depth + 1), ind S l x * avg F σ l η x

theorem tail_nonneg (hσ : ∀ x, 0 < σ x) (S : ℕ → X → Prop) {η : X → ℝ} (hη : ∀ x, 0 ≤ η x)
    (k : ℕ) (x : X) : 0 ≤ tail F σ S η k x :=
  Finset.sum_nonneg fun l _ => mul_nonneg (ind_nonneg S l x) (avg_nonneg F hσ fun y _ => hη y)

/-- **Pointwise control of the oscillation** by averages over a larger sparse family. -/
theorem osc_le_tail (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD1 : 1 ≤ D) (hD : Doubling F σ D)
    {S₀ : ℕ → X → Prop} {Λ₀ : ℝ} (hS₀ : Carleson F σ S₀ Λ₀) {η b : X → ℝ} {B : ℝ}
    (hη : ∀ x, 0 ≤ η x) (hB : 0 ≤ B) (hb : BloomBMO F σ η b B) :
    ∃ S : ℕ → X → Prop, Carleson F σ S (2 * (1 + Λ₀)) ∧ (∀ k x, S₀ k x → S k x) ∧
      ∀ k ≤ F.depth, ∀ x, S k x → osc F σ b k x ≤ 2 * D * B * tail F σ S η k x := by
  set H : Unit → ℕ → X → ℝ := fun _ k => osc F σ b k with hH
  have hH0 : ∀ i k x, 0 ≤ H i k x := fun _ _ _ => abs_nonneg _
  set S := Stop F σ S₀ H 2 with hS
  set P := par F σ S₀ H 2 with hP
  have hcar : Carleson F σ S (2 * (1 + Λ₀)) :=
    stop_carleson F S₀ H 2 hσ (by simp) two_pos hH0 hS₀
  refine ⟨S, hcar, fun k x h => ?_, fun k hk x hSk => ?_⟩
  · cases k with
    | zero => rfl
    | succ k => exact mem_of_initial F S₀ H 2 h
  have hDB : 0 ≤ 2 * D * B := by positivity
  have hterm : ∀ l, 0 ≤ ind S l x * avg F σ l η x := fun l =>
    mul_nonneg (ind_nonneg S l x) (avg_nonneg F hσ fun y _ => hη y)
  have hPk : P k x = k := hSk
  -- the oscillation relative to the last selected cell
  have hlast : ∀ n ≤ F.depth, avg F σ n (H () (P n x)) x ≤ 2 * (B * avg F σ (P n x) η x) := by
    intro n hn
    refine (avg_le_of_par F S₀ H 2 hσ one_le_two hH0 n x ()).trans ?_
    exact mul_le_mul_of_nonneg_left (hb _ ((par_le F S₀ H 2 n x).trans hn) x) zero_le_two
  have hdiff : ∀ p n, p ≤ n → |avg F σ n b x - avg F σ p b x| ≤ avg F σ n (H () p) x := by
    intro p n hpn
    have e : avg F σ n b x - avg F σ p b x =
        avg F σ n (fun y => b y - avg F σ p b y) x := by
      have := avg_add F (σ := σ) n b (fun y => -1 * avg F σ p b y) x
      rw [avg_smul, avg_of_meas F hσ ((avg_meas F σ p b).mono F hpn)] at this
      rw [show (fun y => b y - avg F σ p b y) = fun y => b y + -1 * avg F σ p b y from
        funext fun y => by ring, this]; ring
    rw [e, abs_le]
    constructor
    · rw [← neg_one_mul, ← avg_smul]
      exact avg_mono F hσ fun y _ => by
        have := neg_abs_le (b y - avg F σ p b y)
        simp only [hH, osc]; linarith
    · exact avg_mono F hσ fun y _ => le_abs_self _
  have chain : ∀ n, k ≤ n → n ≤ F.depth → k ≤ P n x ∧ |avg F σ (P n x) b x - avg F σ k b x| ≤
      2 * D * B * ∑ l ∈ Ico k (P n x), ind S l x * avg F σ l η x := by
    intro n hkn
    induction n, hkn using Nat.le_induction with
    | base => intro _; rw [hPk]; simp
    | succ n hkn ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      by_cases hst : S (n + 1) x
      swap
      · have e : P (n + 1) x = P n x := par_succ_of_not F S₀ H 2 n x hst
        rw [e]; exact ⟨h1, h2⟩
      have e : P (n + 1) x = n + 1 := hst
      have hPn : P n x ≤ n := par_le F S₀ H 2 n x
      have hSp : S (P n x) x := stop_par F S₀ H 2 n x
      rw [e]
      refine ⟨by omega, ?_⟩
      have h3 : |avg F σ (n + 1) b x - avg F σ (P n x) b x| ≤
          2 * D * B * (ind S (P n x) x * avg F σ (P n x) η x) := by
        refine (hdiff _ _ (by omega)).trans ((avg_succ_le F hσ hD (by omega)
          (hH0 () (P n x)) x).trans ?_)
        rw [show ind S (P n x) x = 1 from ite_eq_left hSp, one_mul]
        calc _ ≤ D * (2 * (B * avg F σ (P n x) η x)) :=
              mul_le_mul_of_nonneg_left (hlast n (by omega)) (by linarith)
          _ = _ := by ring
      have h4 : ∑ l ∈ Ico k (P n x), ind S l x * avg F σ l η x +
          ind S (P n x) x * avg F σ (P n x) η x ≤
            ∑ l ∈ Ico k (n + 1), ind S l x * avg F σ l η x := by
        rw [← Finset.sum_Ico_succ_top h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (by omega)) fun l _ _ => hterm l
      calc _ ≤ |avg F σ (n + 1) b x - avg F σ (P n x) b x| +
            |avg F σ (P n x) b x - avg F σ k b x| := abs_sub_le _ _ _
        _ ≤ 2 * D * B * (∑ l ∈ Ico k (P n x), ind S l x * avg F σ l η x +
            ind S (P n x) x * avg F σ (P n x) η x) := by rw [mul_add]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hDB
  obtain ⟨h1, h2⟩ := chain F.depth hk le_rfl
  have hPN : P F.depth x ≤ F.depth := par_le F S₀ H 2 _ x
  have hSp : S (P F.depth x) x := stop_par F S₀ H 2 _ x
  have h3 := (hdiff _ _ hPN).trans (hlast F.depth le_rfl)
  rw [avg_depth F hσ] at h3
  have hη0 : 0 ≤ avg F σ (P F.depth x) η x := avg_nonneg F hσ fun y _ => hη y
  have h5 : ∑ l ∈ Ico k (P F.depth x), ind S l x * avg F σ l η x +
      avg F σ (P F.depth x) η x ≤ tail F σ S η k x := by
    have : ind S (P F.depth x) x * avg F σ (P F.depth x) η x = avg F σ (P F.depth x) η x := by
      rw [show ind S (P F.depth x) x = 1 from ite_eq_left hSp, one_mul]
    rw [← this, ← Finset.sum_Ico_succ_top h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (by omega)) fun l _ _ => hterm l
  have h6 : 2 * (B * avg F σ (P F.depth x) η x) ≤ 2 * D * B * avg F σ (P F.depth x) η x := by
    have := mul_le_mul_of_nonneg_right hD1 (mul_nonneg hB hη0)
    linarith
  calc osc F σ b k x ≤ |b x - avg F σ (P F.depth x) b x| +
        |avg F σ (P F.depth x) b x - avg F σ k b x| := abs_sub_le _ _ _
    _ ≤ 2 * D * B * (∑ l ∈ Ico k (P F.depth x), ind S l x * avg F σ l η x +
        avg F σ (P F.depth x) η x) := by rw [mul_add]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hDB

/-- The operator `f ↦ η · A f`, where `A` is the averaging operator over the family `S`. -/
noncomputable def wOp (σ : X → ℝ) (S : ℕ → X → Prop) (η f : X → ℝ) (x : X) : ℝ :=
  η x * sparseOp F σ S f x

theorem wOp_iter_nonneg (hσ : ∀ x, 0 < σ x) (S : ℕ → X → Prop) {η f : X → ℝ}
    (hη : ∀ x, 0 ≤ η x) (hf : ∀ x, 0 ≤ f x) (i : ℕ) : ∀ x, 0 ≤ (wOp F σ S η)^[i] f x := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun x => mul_nonneg (hη x) (sparseOp_nonneg F hσ S ih x)

theorem pow_sum_le (a : ℕ → ℝ) (ha : ∀ l, 0 ≤ a l) (i n k : ℕ) (hk : k ≤ n) :
    (∑ l ∈ Ico k n, a l) ^ (i + 1) ≤
      (i + 1) * ∑ l ∈ Ico k n, a l * (∑ r ∈ Ico l n, a r) ^ i := by
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    set u := ∑ l ∈ Ico (k + 1) n, a l with hu
    have hu0 : 0 ≤ u := Finset.sum_nonneg fun l _ => ha l
    have e : ∑ l ∈ Ico k n, a l = a k + u := Finset.sum_eq_sum_Ico_succ_bot hk a
    rw [Finset.sum_eq_sum_Ico_succ_bot hk (fun l => a l * (∑ r ∈ Ico l n, a r) ^ i), e, mul_add]
    have h1 : (a k + u) ^ (i + 1) ≤ u ^ (i + 1) + (i + 1) * (a k * (a k + u) ^ i) := by
      rcases (add_nonneg (ha k) hu0).eq_or_lt with h0 | h0
      · have h2 : a k = 0 := by linarith [ha k]
        have h3 : u = 0 := by linarith
        rw [h2, h3]; simp
      · have hb := one_add_mul_le_pow (a := u / (a k + u) - 1)
          (by have := div_nonneg hu0 h0.le; linarith) (i + 1)
        rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos h0 _)] at hb
        have e2 : (1 + ((i + 1 : ℕ) : ℝ) * (u / (a k + u) - 1)) * (a k + u) ^ (i + 1) =
            (a k + u) ^ (i + 1) - (i + 1) * (a k * (a k + u) ^ i) := by
          rw [pow_succ]; push_cast; field_simp; ring
        rw [e2] at hb
        linarith
    linarith

/-- Powers of tails are absorbed by iterates of the sparse operator. -/
theorem sum_tail_pow_le (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} (hS : ∀ k, Meas F k (S k))
    {η f : X → ℝ} (hη : ∀ x, 0 ≤ η x) (hf : ∀ x, 0 ≤ f x) (i : ℕ) :
    ∀ k ≤ F.depth, ∀ h : X → ℝ, (∀ x, 0 ≤ h x) → Meas F k h →
      ∑ x, σ x * (h x * (tail F σ S η k x ^ i * f x)) ≤
        (i.factorial : ℝ) * ∑ x, σ x * (h x * (wOp F σ S η)^[i] f x) := by
  induction i with
  | zero => intro k _ h _ _; simp
  | succ i ih =>
    intro k hk h h0 hh
    set u := (wOp F σ S η)^[i] f with hu
    have hu0 : ∀ x, 0 ≤ u x := wOp_iter_nonneg F hσ S hη hf i
    have ha : ∀ l x, 0 ≤ avg F σ l η x := fun l x => avg_nonneg F hσ fun y _ => hη y
    have hau : ∀ l x, 0 ≤ avg F σ l u x := fun l x => avg_nonneg F hσ fun y _ => hu0 y
    have hm : ∀ l, k ≤ l → Meas F l fun x => h x * (ind S l x * avg F σ l η x) :=
      fun l hl x y hxy => by
        simp only [hh x y (nested_le F hl hxy), ind_meas F hS l x y hxy, avg_meas F σ l η x y hxy]
    have hm' : ∀ l, k ≤ l → Meas F l fun x => h x * (ind S l x * avg F σ l u x) :=
      fun l hl x y hxy => by
        simp only [hh x y (nested_le F hl hxy), ind_meas F hS l x y hxy, avg_meas F σ l u x y hxy]
    have step1 : ∑ x, σ x * (h x * (tail F σ S η k x ^ (i + 1) * f x)) ≤
        (i + 1) * ∑ l ∈ Ico k (F.depth + 1), ∑ x, σ x * (h x * (ind S l x * avg F σ l η x) *
          (tail F σ S η l x ^ i * f x)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := pow_sum_le (fun l => ind S l x * avg F σ l η x)
        (fun l => mul_nonneg (ind_nonneg S l x) (ha l x)) i (F.depth + 1) k (by omega)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (hσ x).le (h0 x)) (hf x))
      calc _ = σ x * h x * f x * (∑ l ∈ Ico k (F.depth + 1), ind S l x * avg F σ l η x) ^ (i + 1) := by
            unfold tail; ring
        _ ≤ _ := h2
        _ = _ := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by unfold tail; ring
    have step2 : ∀ l ∈ Ico k (F.depth + 1), ∑ x, σ x * (h x * (ind S l x * avg F σ l η x) *
        (tail F σ S η l x ^ i * f x)) ≤
        (i.factorial : ℝ) * ∑ x, σ x * (h x * (ind S l x * avg F σ l u x) * η x) := by
      intro l hl
      rw [mem_Ico] at hl
      refine (ih l (by omega) _ (fun x => mul_nonneg (h0 x) (mul_nonneg (ind_nonneg S l x) (ha l x)))
        (hm l hl.1)).trans (le_of_eq ?_)
      rw [← sum_avg F hσ (hm l hl.1) u, ← sum_avg F hσ (hm' l hl.1) η]
      congr 1; exact Finset.sum_congr rfl fun x _ => by ring
    have step3 : ∑ l ∈ Ico k (F.depth + 1), ∑ x, σ x * (h x * (ind S l x * avg F σ l u x) * η x) ≤
        ∑ x, σ x * (h x * (wOp F σ S η)^[i + 1] f x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Function.iterate_succ_apply', ← hu]
      have h3 : ∑ l ∈ Ico k (F.depth + 1), ind S l x * avg F σ l u x ≤ sparseOp F σ S u x := by
        unfold sparseOp
        rw [Finset.range_eq_Ico]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le k))
          fun l _ _ => mul_nonneg (ind_nonneg S l x) (hau l x)
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (hσ x).le (h0 x)) (hη x))
      calc _ = σ x * h x * η x * ∑ l ∈ Ico k (F.depth + 1), ind S l x * avg F σ l u x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        _ ≤ _ := h4
        _ = _ := by unfold wOp; ring
    calc _ ≤ _ := step1
      _ ≤ (i + 1) * ∑ l ∈ Ico k (F.depth + 1), (i.factorial : ℝ) *
          ∑ x, σ x * (h x * (ind S l x * avg F σ l u x) * η x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum step2) (by positivity)
      _ = ((i + 1).factorial : ℝ) * ∑ l ∈ Ico k (F.depth + 1),
          ∑ x, σ x * (h x * (ind S l x * avg F σ l u x) * η x) := by
          rw [← Finset.mul_sum, Nat.factorial_succ]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left step3 (Nat.cast_nonneg _)

/-- Averages of oscillations over selected cells. -/
theorem avg_osc_pow_le (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} (hS : ∀ k, Meas F k (S k))
    {η b f : X → ℝ} (hη : ∀ x, 0 ≤ η x) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (hosc : ∀ k ≤ F.depth, ∀ x, S k x → osc F σ b k x ≤ c * tail F σ S η k x) (i : ℕ)
    {k : ℕ} (hk : k ≤ F.depth) {z : X} (hz : S k z) :
    avg F σ k (fun y => osc F σ b k y ^ i * f y) z ≤
      c ^ i * (i.factorial : ℝ) * avg F σ k ((wOp F σ S η)^[i] f) z := by
  have h1 : avg F σ k (fun y => osc F σ b k y ^ i * f y) z ≤
      avg F σ k (fun y => c ^ i * (tail F σ S η k y ^ i * f y)) z := by
    refine avg_mono F hσ fun y hy => ?_
    have h2 := hosc k hk y (by rw [hS k y z hy]; exact hz)
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h2 i) (hf y)
  refine h1.trans ?_
  rw [avg_smul, mul_assoc, ← avg_smul F k (i.factorial : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc i)
  refine avg_le_of_sum F hσ (fun h h0 hh => ?_) z
  refine (sum_tail_pow_le F hσ hS hη hf i k hk h h0 hh).trans (le_of_eq ?_)
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

/-- One application of `wOp` moves between two consecutive weights. -/
theorem wOp_le (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} {Λ : ℝ} (hΛ : 0 < Λ)
    (hS : Carleson F σ S Λ) {w v η : X → ℝ} {K : ℝ} (hw : ScalarA2 F σ w K)
    (hv : ∀ x, η x ^ 2 * v x = w x) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    wnorm σ v (wOp F σ S η f) ≤ 4 * Λ * K * wnorm σ w f := by
  refine le_trans (le_of_eq ?_) (sparseOp_le F hσ hΛ hS hw hf)
  unfold wnorm wOp; congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [← hv x]; ring

/-- **A chain of weights.**  Two-weight bounds for iterated commutators when the two weights are
joined by a chain of `A₂` weights with ratio `η²`. -/
theorem bloom_chain (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD1 : 1 ≤ D) (hD : Doubling F σ D)
    {L : X → X → ℂ} {C Λ : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hL : LocalSparse F σ L 1 C Λ) (m : ℕ)
    {w : ℕ → X → ℝ} {K : ℕ → ℝ} (hw : ∀ i ≤ m, ScalarA2 F σ (w i) (K i)) (hK : ∀ i, 0 ≤ K i)
    {η b : X → ℝ} {B : ℝ} (hη : ∀ x, 0 ≤ η x) (hchain : ∀ i < m, ∀ x, η x ^ 2 * w (i + 1) x = w i x)
    (hB : 0 ≤ B) (hb : BloomBMO F σ η b B) (f g : X → ℂ) :
    ‖cform L b m f g‖ ≤ 512 * ((m : ℝ) + 1) ^ 3 * (m.factorial : ℝ) * 48 ^ m * (C * Λ) *
      (D * B) ^ m * (∏ i ∈ range (m + 1), K i) *
        (wnorm σ (w 0) (fun x => ‖f x‖) * wnorm σ (fun x => 1 / w m x) fun x => ‖g x‖) := by
  obtain ⟨S₀, hS₀, hdom⟩ := cform_sparse F hσ le_rfl hC hΛ hL b m f g
  obtain ⟨S, hS, hsub, hosc⟩ := osc_le_tail F hσ hD1 hD hS₀ hη hB hb
  norm_num at hS
  set c := 2 * D * B with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set f' : X → ℝ := fun x => ‖f x‖ with hf'
  set g' : X → ℝ := fun x => ‖g x‖ with hg'
  have hf0 : ∀ x, 0 ≤ f' x := fun _ => norm_nonneg _
  have hg0 : ∀ x, 0 ≤ g' x := fun _ => norm_nonneg _
  set T := wOp F σ S η with hT
  have hTf := fun i => wOp_iter_nonneg F hσ S hη hf0 i
  have hTg := fun i => wOp_iter_nonneg F hσ S hη hg0 i
  have hwi : ∀ i ≤ m, ScalarA2 F σ (fun x => 1 / w i x) (K i) := fun i hi => (hw i hi).inv F
  -- the iterates along the chain
  have hfi : ∀ i ≤ m, wnorm σ (w i) (T^[i] f') ≤
      (∏ j ∈ range i, 24 * K j) * wnorm σ (w 0) f' := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Finset.prod_range_succ]
      have h1 := wOp_le F hσ (by norm_num) hS (hw i (by omega)) (hchain i (by omega)) (hTf i)
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega))
        (show 0 ≤ 4 * 6 * K i by have := hK i; positivity)
      refine h2.trans (le_of_eq (by ring))
  have hgi : ∀ i ≤ m, wnorm σ (fun x => 1 / w (m - i) x) (T^[i] g') ≤
      (∏ j ∈ range i, 24 * K (m - j)) * wnorm σ (fun x => 1 / w m x) g' := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Finset.prod_range_succ]
      have h1 := wOp_le F hσ (by norm_num) hS (hwi (m - i) (by omega))
        (v := fun x => 1 / w (m - (i + 1)) x) (η := η) (fun x => by
          have h3 := hchain (m - (i + 1)) (by omega) x
          rw [show m - (i + 1) + 1 = m - i by omega] at h3
          have h4 := (hw (m - (i + 1)) (by omega)).pos x
          have h5 := (hw (m - i) (by omega)).pos x
          rw [← h3] at h4 ⊢
          have h6 : η x ≠ 0 := by rintro h0; rw [h0] at h4; simp at h4
          field_simp) (hTg i)
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega))
        (show 0 ≤ 4 * 6 * K (m - i) by have := hK (m - i); positivity)
      refine h2.trans (le_of_eq (by ring))
  set E := wnorm σ (w 0) f' * wnorm σ (fun x => 1 / w m x) g' with hE
  have hE0 : 0 ≤ E := mul_nonneg (wnorm_nonneg _ _ _) (wnorm_nonneg _ _ _)
  set Pr := ∏ i ∈ range (m + 1), K i with hPr
  have hPr0 : 0 ≤ Pr := Finset.prod_nonneg fun i _ => hK i
  have hform : ∀ i ≤ m, sparseForm F σ S₀ (T^[i] f') (T^[m - i] g') ≤ 8 * 24 ^ m * Pr * E := by
    intro i hi
    have h1 := sparseForm_le F hσ two_pos hS₀ (hw i hi) (hTf i) (hTg (m - i))
    have h2 := hfi i hi
    have h3 := hgi (m - i) (by omega)
    rw [show m - (m - i) = i by omega] at h3
    have p1 : 0 ≤ ∏ j ∈ range i, 24 * K j :=
      Finset.prod_nonneg fun j _ => mul_nonneg (by norm_num) (hK j)
    have h4 := mul_le_mul h2 h3 (wnorm_nonneg _ _ _) (mul_nonneg p1 (wnorm_nonneg _ _ _))
    refine h1.trans ((mul_le_mul_of_nonneg_left h4
      (show 0 ≤ 4 * 2 * K i by have := hK i; positivity)).trans (le_of_eq ?_))
    have e1 : ∏ j ∈ range (m - i), 24 * K (m - j) = 24 ^ (m - i) * ∏ j ∈ Ico (i + 1) (m + 1), K j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      rw [Finset.prod_Ico_eq_prod_range, show m + 1 - (i + 1) = m - i by omega,
        ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [mem_range] at hj; congr 1; omega
    have e2 : ∏ j ∈ range i, 24 * K j = 24 ^ i * ∏ j ∈ range i, K j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have e3 : Pr = (∏ j ∈ range i, K j) * K i * ∏ j ∈ Ico (i + 1) (m + 1), K j := by
      rw [← Finset.prod_range_succ, Finset.prod_range_mul_prod_Ico _ (by omega)]
    have e4 : (24 : ℝ) ^ m = 24 ^ i * 24 ^ (m - i) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2, e3, e4]; ring
  -- estimate of the sparse form of the commutator
  have hsum : ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S₀ k x * ∑ i ∈ range (m + 1),
      (m.choose i : ℝ) * (pavg F σ 1 k (fun y => osc F σ b k y ^ i * ‖f y‖) x *
        pavg F σ 1 k (fun y => osc F σ b k y ^ (m - i) * ‖g y‖) x)) ≤
      c ^ m * (m.factorial : ℝ) * ∑ i ∈ range (m + 1),
        sparseForm F σ S₀ (T^[i] f') (T^[m - i] g') := by
    simp only [pavg_one]
    calc _ ≤ ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S₀ k x * ∑ i ∈ range (m + 1),
          c ^ m * (m.factorial : ℝ) * (avg F σ k (T^[i] f') x * avg F σ k (T^[m - i] g') x)) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left ?_ (hσ x).le
          by_cases hx : S₀ k x
          swap
          · rw [show ind S₀ k x = 0 from ite_eq_right hx]; simp
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (ind_nonneg S₀ k x)
          have hk' : k ≤ F.depth := by have := mem_range.1 hk; omega
          have hi' : i ≤ m := by have := mem_range.1 hi; omega
          have a1 := avg_osc_pow_le F hσ hS.meas hη hf0 hc0 hosc i hk' (hsub k x hx)
          have a2 := avg_osc_pow_le F hσ hS.meas hη hg0 hc0 hosc (m - i) hk' (hsub k x hx)
          have n1 : 0 ≤ avg F σ k (T^[i] f') x := avg_nonneg F hσ fun y _ => hTf i y
          have n2 : 0 ≤ avg F σ k (fun y => osc F σ b k y ^ (m - i) * g' y) x :=
            avg_nonneg F hσ fun y _ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hg0 y)
          have a3 := mul_le_mul a1 a2 n2 (by positivity)
          refine (mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (m.choose i))).trans (le_of_eq ?_)
          have e5 : (m.factorial : ℝ) = m.choose i * i.factorial * (m - i).factorial := by
            exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi').symm
          have e6 : c ^ m = c ^ i * c ^ (m - i) := by rw [← pow_add]; congr 1; omega
          rw [e5, e6]; ring
      _ = _ := by
          unfold sparseForm
          rw [Finset.sum_comm (s := range (m + 1)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm (s := range (m + 1)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hsum2 : ∑ i ∈ range (m + 1), sparseForm F σ S₀ (T^[i] f') (T^[m - i] g') ≤
      ((m : ℝ) + 1) * (8 * 24 ^ m * Pr * E) := by
    refine (Finset.sum_le_sum fun i hi => hform i (by have := mem_range.1 hi; omega)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl
  refine hdom.trans ?_
  calc _ ≤ 64 * ((m : ℝ) + 1) ^ 2 * C * Λ * (c ^ m * (m.factorial : ℝ) *
        (((m : ℝ) + 1) * (8 * 24 ^ m * Pr * E))) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity)))
          (by positivity)
    _ = _ := by
        have e7 : (48 : ℝ) ^ m = 2 ^ m * 24 ^ m := by rw [← mul_pow]; norm_num
        rw [hc, e7, show 2 * D * B = 2 * (D * B) by ring, mul_pow]; ring

/-- Geometric means of two `A₂` weights. -/
theorem scalarA2_interp (hσ : ∀ x, 0 < σ x) {μ lam : X → ℝ} {K K' : ℝ} (hμ : ScalarA2 F σ μ K)
    (hl : ScalarA2 F σ lam K') {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ScalarA2 F σ (fun x => μ x ^ (1 - θ) * lam x ^ θ) (K ^ (1 - θ) * K' ^ θ) := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hμ
  rcases h1.eq_or_lt with rfl | h1
  · simpa using hl
  have h1' : 0 < 1 - θ := by linarith
  have hconj : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ h1']; linarith, by simp⟩
  have key : ∀ {u v : X → ℝ}, (∀ x, 0 < u x) → (∀ x, 0 < v x) → ∀ k x,
      avg F σ k (fun y => u y ^ (1 - θ) * v y ^ θ) x ≤
        avg F σ k u x ^ (1 - θ) * avg F σ k v x ^ θ := by
    intro u v hu hv k x
    have h := avg_holder F hσ hconj k (fun y => Real.rpow_nonneg (hu y).le (1 - θ))
      (fun y => Real.rpow_nonneg (hv y).le θ) x
    have e1 : ∀ y, (u y ^ (1 - θ)) ^ (1 / (1 - θ)) = u y := fun y => by
      rw [← Real.rpow_mul (hu y).le, mul_one_div_cancel h1'.ne', Real.rpow_one]
    have e2 : ∀ y, (v y ^ θ) ^ (1 / θ) = v y := fun y => by
      rw [← Real.rpow_mul (hv y).le, mul_one_div_cancel h0.ne', Real.rpow_one]
    simpa only [e1, e2, one_div_one_div] using h
  refine ⟨fun x => mul_pos (Real.rpow_pos_of_pos (hμ.pos x) _)
    (Real.rpow_pos_of_pos (hl.pos x) _), fun k hk x => ?_⟩
  have e : (fun y => 1 / (μ y ^ (1 - θ) * lam y ^ θ)) =
      fun y => (1 / μ y) ^ (1 - θ) * (1 / lam y) ^ θ := by
    funext y
    rw [Real.div_rpow zero_le_one (hμ.pos y).le, Real.div_rpow zero_le_one (hl.pos y).le,
      Real.one_rpow, Real.one_rpow, div_mul_div_comm, one_mul]
  rw [e]
  have a1 : 0 ≤ avg F σ k μ x := avg_nonneg F hσ fun y _ => (hμ.pos y).le
  have a2 : 0 ≤ avg F σ k lam x := avg_nonneg F hσ fun y _ => (hl.pos y).le
  have b1 : 0 ≤ avg F σ k (fun y => 1 / μ y) x := avg_nonneg F hσ fun y _ => ((hμ.inv F).pos y).le
  have b2 : 0 ≤ avg F σ k (fun y => 1 / lam y) x :=
    avg_nonneg F hσ fun y _ => ((hl.inv F).pos y).le
  have n : 0 ≤ avg F σ k (fun y => (1 / μ y) ^ (1 - θ) * (1 / lam y) ^ θ) x :=
    avg_nonneg F hσ fun y _ => mul_nonneg (Real.rpow_nonneg ((hμ.inv F).pos y).le _)
      (Real.rpow_nonneg ((hl.inv F).pos y).le _)
  calc _ ≤ (avg F σ k μ x ^ (1 - θ) * avg F σ k lam x ^ θ) *
        (avg F σ k (fun y => 1 / μ y) x ^ (1 - θ) * avg F σ k (fun y => 1 / lam y) x ^ θ) :=
        mul_le_mul (key hμ.pos hl.pos k x) (key (hμ.inv F).pos (hl.inv F).pos k x) n (by positivity)
    _ = (avg F σ k μ x * avg F σ k (fun y => 1 / μ y) x) ^ (1 - θ) *
        (avg F σ k lam x * avg F σ k (fun y => 1 / lam y) x) ^ θ := by
        rw [Real.mul_rpow a1 b1, Real.mul_rpow a2 b2]; ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (mul_nonneg a1 b1) (hμ.bound k hk x) h1'.le)
        (Real.rpow_le_rpow (mul_nonneg a2 b2) (hl.bound k hk x) h0.le)
        (Real.rpow_nonneg (mul_nonneg a2 b2) _)
        (Real.rpow_nonneg ((mul_nonneg a1 b1).trans (hμ.bound k hk x)) _)

/-- **Two-weight bounds for iterated commutators.**  The oscillation of `b` is measured by the
weight `(μ/λ)^(1/(2m))`, and the bound involves the power `(m+1)/2` of both constants. -/
theorem bloom_iterated (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD1 : 1 ≤ D) (hD : Doubling F σ D)
    {L : X → X → ℂ} {C Λ : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hL : LocalSparse F σ L 1 C Λ) {m : ℕ}
    (hm : 1 ≤ m) {μ lam : X → ℝ} {K K' : ℝ} (hμ : ScalarA2 F σ μ K) (hl : ScalarA2 F σ lam K')
    {b : X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : BloomBMO F σ (fun x => (μ x / lam x) ^ (1 / (2 * (m : ℝ)))) b B) (f g : X → ℂ) :
    ‖cform L b m f g‖ ≤ 512 * ((m : ℝ) + 1) ^ 3 * (m.factorial : ℝ) * 48 ^ m * (C * Λ) *
      (D * B) ^ m * (K * K') ^ (((m : ℝ) + 1) / 2) *
        (wnorm σ μ (fun x => ‖f x‖) * wnorm σ (fun x => 1 / lam x) fun x => ‖g x‖) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp [cform, wnorm]
  have hK : 0 < K := one_pos.trans_le (hμ.one_le F hσ x0)
  have hK' : 0 < K' := one_pos.trans_le (hl.one_le F hσ x0)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := bloom_chain F hσ hD1 hD hC hΛ hL m
    (w := fun i x => μ x ^ (1 - (i : ℝ) / m) * lam x ^ ((i : ℝ) / m))
    (K := fun i => K ^ (1 - (i : ℝ) / m) * K' ^ ((i : ℝ) / m))
    (fun i hi => scalarA2_interp F hσ hμ hl (by positivity)
      (by rw [div_le_one hm0]; exact_mod_cast hi))
    (fun i => by positivity) (η := fun x => (μ x / lam x) ^ (1 / (2 * (m : ℝ))))
    (fun x => Real.rpow_nonneg (div_nonneg (hμ.pos x).le (hl.pos x).le) _)
    (fun i _ x => by
      have p := hμ.pos x
      have q := hl.pos x
      rw [← Real.rpow_two, ← Real.rpow_mul (div_pos p q).le, Real.div_rpow p.le q.le]
      have e1 : μ x ^ (1 - (i : ℝ) / m) =
          μ x ^ (1 / (2 * (m : ℝ)) * 2) * μ x ^ (1 - ((i + 1 : ℕ) : ℝ) / m) := by
        rw [← Real.rpow_add p]; congr 1; push_cast; field_simp; ring
      have e2 : lam x ^ (((i + 1 : ℕ) : ℝ) / m) =
          lam x ^ (1 / (2 * (m : ℝ)) * 2) * lam x ^ ((i : ℝ) / m) := by
        rw [← Real.rpow_add q]; congr 1; push_cast; field_simp; ring
      rw [e1, e2]
      have := (Real.rpow_pos_of_pos q (1 / (2 * (m : ℝ)) * 2)).ne'
      field_simp)
    hB hb f g
  have e0 : (fun x => μ x ^ (1 - ((0 : ℕ) : ℝ) / m) * lam x ^ (((0 : ℕ) : ℝ) / m)) = μ := by
    funext x; simp
  have em : (fun x => 1 / (μ x ^ (1 - (m : ℝ) / m) * lam x ^ ((m : ℝ) / m))) =
      fun x => 1 / lam x := by
    funext x; rw [div_self hm0.ne']; simp
  have eK : ∏ i ∈ range (m + 1), K ^ (1 - (i : ℝ) / m) * K' ^ ((i : ℝ) / m) =
      (K * K') ^ (((m : ℝ) + 1) / 2) := by
    have hs : ∑ i ∈ range (m + 1), (i : ℝ) / m = ((m : ℝ) + 1) / 2 := by
      rw [← Finset.sum_div]
      have := Finset.sum_range_id_mul_two (m + 1)
      rw [Nat.add_sub_cancel] at this
      have h2 : (∑ i ∈ range (m + 1), (i : ℝ)) * 2 = ((m : ℝ) + 1) * m := by
        have h3 := congrArg (Nat.cast : ℕ → ℝ) this
        push_cast at h3; exact h3
      field_simp; linarith
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hK, ← Real.rpow_sum_of_pos hK',
      Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.mul_rpow hK.le hK'.le]
    congr 2; push_cast; ring
  simp only [e0, em, eK] at h
  exact h

end SparseMatrixBloom
