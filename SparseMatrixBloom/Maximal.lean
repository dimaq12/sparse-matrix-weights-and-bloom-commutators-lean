import SparseMatrixBloom.Filtration

/-!
# Maximal functions of finite filtrations

The maximal function started at a level `j`, the telescoping identity on its jumps, and its
consequences: the sharp `L^p` bound, the Coifman–Rochberg estimate and a reverse Hölder inequality.
-/

open Finset

namespace SparseMatrixBloom

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}

/-- The maximum of the averages over the levels `j, …, j + n`. -/
noncomputable def mx (σ : X → ℝ) (f : X → ℝ) (j : ℕ) : ℕ → X → ℝ
  | 0 => avg F σ j f
  | n + 1 => fun x => max (mx σ f j n x) (avg F σ (j + n + 1) f x)

theorem mx_meas (f : X → ℝ) (j : ℕ) : ∀ n, Meas F (j + n) (mx F σ f j n)
  | 0 => avg_meas F σ j f
  | n + 1 => fun x y h => by
    simp only [mx]
    rw [mx_meas f j n x y (nested_le F (by omega) h), avg_meas F σ (j + n + 1) f x y h]

theorem mx_le_succ (f : X → ℝ) (j n : ℕ) (x : X) : mx F σ f j n x ≤ mx F σ f j (n + 1) x :=
  le_max_left _ _

theorem mx_mono (f : X → ℝ) (j : ℕ) (x : X) : Monotone fun n => mx F σ f j n x :=
  monotone_nat_of_le_succ fun n => mx_le_succ F f j n x

theorem avg_le_mx (f : X → ℝ) (j n : ℕ) {i : ℕ} (hi : i ≤ n) (x : X) :
    avg F σ (j + i) f x ≤ mx F σ f j n x := by
  refine le_trans ?_ (mx_mono F f j x hi)
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_max_right _ _

theorem mx_le (f : X → ℝ) (j : ℕ) {x : X} {c : ℝ} : ∀ n : ℕ,
    (∀ i ≤ n, avg F σ (j + i) f x ≤ c) → mx F σ f j n x ≤ c
  | 0 => fun h => h 0 le_rfl
  | n + 1 => fun h => max_le (mx_le f j n fun i hi => h i (by omega)) (h (n + 1) le_rfl)

theorem mx_nonneg (hσ : ∀ x, 0 < σ x) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (j n : ℕ) (x : X) :
    0 ≤ mx F σ f j n x :=
  (avg_nonneg F hσ fun y _ => hf y).trans (avg_le_mx F f j n (Nat.zero_le n) x)

theorem mx_split (f : X → ℝ) (j n : ℕ) (x : X) : ∀ l,
    mx F σ f j (n + 1 + l) x = max (mx F σ f j n x) (mx F σ f (j + n + 1) l x)
  | 0 => rfl
  | l + 1 => by
    change max (mx F σ f j (n + 1 + l) x) (avg F σ (j + (n + 1 + l) + 1) f x) = _
    rw [mx_split f j n x l, max_assoc]
    congr 2
    rw [show j + (n + 1 + l) + 1 = j + n + 1 + l + 1 by omega]

/-- On the set where the maximal function jumps, its new value is an average. -/
theorem jump_sum (hσ : ∀ x, 0 < σ x) (B : ℝ → ℝ) (f : X → ℝ) (j n : ℕ) {h : X → ℝ}
    (hh : Meas F (j + n + 1) h) :
    ∑ x, σ x * (h x * (B (mx F σ f j (n + 1) x) - B (mx F σ f j n x)) * f x) =
      ∑ x, σ x * (h x * (B (mx F σ f j (n + 1) x) - B (mx F σ f j n x)) *
        mx F σ f j (n + 1) x) := by
  have hm : Meas F (j + n + 1)
      fun x => h x * (B (mx F σ f j (n + 1) x) - B (mx F σ f j n x)) := fun x y hxy => by
    simp only [hh x y hxy, mx_meas F f j (n + 1) x y hxy,
      mx_meas F f j n x y (nested_le F (by omega) hxy)]
  rw [← sum_avg F hσ hm f]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases le_total (avg F σ (j + n + 1) f x) (mx F σ f j n x) with hc | hc
  · have : mx F σ f j (n + 1) x = mx F σ f j n x := max_eq_left hc
    rw [this]; simp
  · have : mx F σ f j (n + 1) x = avg F σ (j + n + 1) f x := max_eq_right hc
    rw [this]

theorem young_jump {p u v : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v ^ p - u ^ p ≤ p / (p - 1) * (v ^ (p - 1) - u ^ (p - 1)) * v := by
  have hp1 : 0 < p - 1 := by linarith
  have hq : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]; refine ⟨hp, ?_⟩; field_simp; ring
  have h := Real.young_inequality_of_nonneg hv (Real.rpow_nonneg hu (p - 1)) hq
  rw [← Real.rpow_mul hu, mul_div_cancel₀ _ hp1.ne'] at h
  have e : v ^ (p - 1) * v = v ^ p := by
    rcases hv.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  have h2 : p / (p - 1) * (v ^ (p - 1) - u ^ (p - 1)) * v =
      p / (p - 1) * (v ^ p) - p / (p - 1) * (v * u ^ (p - 1)) := by rw [← e]; ring
  rw [h2]
  have h3 : p / (p - 1) * (v * u ^ (p - 1)) ≤
      p / (p - 1) * (v ^ p / p + u ^ p / (p / (p - 1))) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : p / (p - 1) * (v ^ p / p + u ^ p / (p / (p - 1))) = v ^ p / (p - 1) + u ^ p := by
    field_simp
  have h5 : p / (p - 1) * v ^ p = v ^ p + v ^ p / (p - 1) := by field_simp; ring
  linarith

/-- The maximal function is dominated in the mean by the function which defines it. -/
theorem mx_self_bound (hσ : ∀ x, 0 < σ x) {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (j : ℕ) {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : Meas F j h) (n : ℕ) :
    ∑ x, σ x * (h x * mx F σ f j n x ^ p) ≤
      p / (p - 1) * ∑ x, σ x * (h x * mx F σ f j n x ^ (p - 1) * f x) := by
  have hp1 : 0 < p - 1 := by linarith
  induction n with
  | zero =>
    have hm : Meas F j fun x => h x * avg F σ j f x ^ (p - 1) := fun x y hxy => by
      simp only [hh x y hxy, avg_meas F σ j f x y hxy]
    have h1 : ∑ x, σ x * (h x * mx F σ f j 0 x ^ p) =
        ∑ x, σ x * (h x * mx F σ f j 0 x ^ (p - 1) * f x) := by
      simp only [mx]
      rw [← sum_avg F hσ hm f]
      refine Finset.sum_congr rfl fun x _ => ?_
      have ha : 0 ≤ avg F σ j f x := avg_nonneg F hσ fun y _ => hf y
      have : avg F σ j f x ^ (p - 1) * avg F σ j f x = avg F σ j f x ^ p := by
        rcases ha.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
      rw [← this]; ring
    rw [h1]
    refine le_mul_of_one_le_left (Finset.sum_nonneg fun x _ => ?_) ?_
    · exact mul_nonneg (hσ x).le (mul_nonneg (mul_nonneg (h0 x)
        (Real.rpow_nonneg (mx_nonneg F hσ hf j 0 x) _)) (hf x))
    · rw [le_div_iff₀ hp1]; linarith
  | succ n ih =>
    have key : ∑ x, σ x * (h x * (mx F σ f j (n + 1) x ^ p - mx F σ f j n x ^ p)) ≤
        p / (p - 1) * ∑ x, σ x * (h x * (mx F σ f j (n + 1) x ^ (p - 1) -
          mx F σ f j n x ^ (p - 1)) * f x) := by
      rw [jump_sum F hσ (fun t => t ^ (p - 1)) f j n (hh.mono F (by omega)), Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left
        (young_jump hp (mx_nonneg F hσ hf j n x) (mx_nonneg F hσ hf j (n + 1) x))
        (mul_nonneg (hσ x).le (h0 x))
      calc _ = σ x * h x * (mx F σ f j (n + 1) x ^ p - mx F σ f j n x ^ p) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have e1 : ∑ x, σ x * (h x * (mx F σ f j (n + 1) x ^ p - mx F σ f j n x ^ p)) =
        ∑ x, σ x * (h x * mx F σ f j (n + 1) x ^ p) - ∑ x, σ x * (h x * mx F σ f j n x ^ p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, σ x * (h x * (mx F σ f j (n + 1) x ^ (p - 1) - mx F σ f j n x ^ (p - 1)) * f x)
        = ∑ x, σ x * (h x * mx F σ f j (n + 1) x ^ (p - 1) * f x) -
          ∑ x, σ x * (h x * mx F σ f j n x ^ (p - 1) * f x) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, mul_sub] at key
    linarith

/-- **The maximal inequality** with the constant `p / (p - 1)`, localised to cells of the
initial level. -/
theorem maximal_Lp (hσ : ∀ x, 0 < σ x) {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (j : ℕ) {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : Meas F j h) (n : ℕ) :
    ∑ x, σ x * (h x * mx F σ f j n x ^ p) ≤
      (p / (p - 1)) ^ p * ∑ x, σ x * (h x * f x ^ p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]; refine ⟨hp, ?_⟩; field_simp; ring
  set A := ∑ x, σ x * (h x * mx F σ f j n x ^ p) with hA
  set B := ∑ x, σ x * (h x * f x ^ p) with hB
  have hM := mx_nonneg F hσ hf j n
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hσ x).le (mul_nonneg (h0 x) (Real.rpow_nonneg (hM x) _))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hσ x).le (mul_nonneg (h0 x) (Real.rpow_nonneg (hf x) _))
  have h1 := mx_self_bound F hσ hp hf j h0 hh n
  have h2 := sum_holder Finset.univ hq (w := fun x => σ x * h x) (f := f)
    (g := fun x => mx F σ f j n x ^ (p - 1)) (fun x _ => mul_nonneg (hσ x).le (h0 x))
    (fun x _ => hf x) (fun x _ => Real.rpow_nonneg (hM x) _)
  have e1 : ∑ x, σ x * h x * (f x * mx F σ f j n x ^ (p - 1)) =
      ∑ x, σ x * (h x * mx F σ f j n x ^ (p - 1) * f x) :=
    Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, σ x * h x * (mx F σ f j n x ^ (p - 1)) ^ (p / (p - 1)) = A :=
    Finset.sum_congr rfl fun x _ => by
      rw [← Real.rpow_mul (hM x), mul_div_cancel₀ _ hp1.ne', mul_assoc]
  have e3 : ∑ x, σ x * h x * f x ^ p = B := Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, e3] at h2
  have h3 : A ≤ p / (p - 1) * (B ^ (1 / p) * A ^ (1 / (p / (p - 1)))) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rcases hA0.eq_or_lt with hz | hz
  · rw [← hz]; positivity
  have h4 : A ^ (1 / p) ≤ p / (p - 1) * B ^ (1 / p) := by
    have h5 : A = A ^ (1 / p) * A ^ (1 / (p / (p - 1))) := by
      rw [← Real.rpow_add hz, one_div, one_div, hq.inv_add_inv_eq_one, Real.rpow_one]
    have h6 : 0 < A ^ (1 / (p / (p - 1))) := Real.rpow_pos_of_pos hz _
    refine le_of_mul_le_mul_right ?_ h6
    rw [← h5]; linarith
  calc A = (A ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hA0, one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ (p / (p - 1) * B ^ (1 / p)) ^ p := Real.rpow_le_rpow (by positivity) h4 hp0.le
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB0,
          one_div_mul_cancel hp0.ne', Real.rpow_one]

theorem concave_jump {δ u v : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1) (hu : 0 < u) (huv : u ≤ v) :
    v ^ δ - u ^ δ ≤ δ / (1 - δ) * (u ^ (δ - 1) - v ^ (δ - 1)) * v := by
  have hv : 0 < v := hu.trans_le huv
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := δ) (w₂ := 1 - δ)
    (p₁ := u ^ (δ - 1) * v) (p₂ := u ^ δ) hδ0.le (by linarith) (by positivity) (by positivity)
    (by ring)
  have e1 : (u ^ (δ - 1) * v) ^ δ * (u ^ δ) ^ (1 - δ) = v ^ δ := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le]
    have : u ^ ((δ - 1) * δ) * u ^ (δ * (1 - δ)) = 1 := by
      rw [← Real.rpow_add hu]; ring_nf; exact Real.rpow_zero u
    linear_combination (v ^ δ) * this
  have e2 : v ^ (δ - 1) * v = v ^ δ := by rw [← Real.rpow_add_one hv.ne']; congr 1; ring
  rw [e1] at h1
  have h3 : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h3]
  have : δ * (u ^ (δ - 1) - v ^ (δ - 1)) * v = δ * (u ^ (δ - 1) * v) - δ * v ^ δ := by
    rw [← e2]; ring
  rw [this]; linarith

/-- **The Coifman–Rochberg estimate**: a power `δ < 1` of the maximal function is an `A₁` weight with
constant `1 / (1 - δ)`. -/
theorem avg_mx_rpow_le (hσ : ∀ x, 0 < σ x) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hpos : ∀ x, 0 < avg F σ 0 f x) (k n : ℕ) (z : X) :
    avg F σ k (fun x => mx F σ f 0 (k + n) x ^ δ) z ≤ 1 / (1 - δ) * mx F σ f 0 k z ^ δ := by
  have h1δ : 0 < 1 - δ := by linarith
  have hM : ∀ i x, 0 < mx F σ f 0 i x := fun i x =>
    (hpos x).trans_le (by simpa using avg_le_mx F (σ := σ) f 0 i (Nat.zero_le i) x)
  have hmk : Meas F k (mx F σ f 0 k) := by simpa using mx_meas F (σ := σ) f 0 k
  have step : ∀ h : X → ℝ, (∀ x, 0 ≤ h x) → Meas F k h → ∀ n,
      ∑ x, σ x * (h x * mx F σ f 0 (k + n) x ^ δ) ≤ ∑ x, σ x * (h x * mx F σ f 0 k x ^ δ) +
        δ / (1 - δ) * ∑ x, σ x * (h x * (mx F σ f 0 k x ^ (δ - 1) -
          mx F σ f 0 (k + n) x ^ (δ - 1)) * f x) := by
    intro h h0 hh n
    induction n with
    | zero => simp
    | succ n ih =>
      have hj := jump_sum F hσ (fun t => t ^ (δ - 1)) f 0 (k + n)
        (hh.mono F (show k ≤ 0 + (k + n) + 1 by omega))
      have key : ∑ x, σ x * (h x * (mx F σ f 0 (k + n + 1) x ^ δ - mx F σ f 0 (k + n) x ^ δ)) ≤
          -(δ / (1 - δ)) * ∑ x, σ x * (h x * (mx F σ f 0 (k + n + 1) x ^ (δ - 1) -
            mx F σ f 0 (k + n) x ^ (δ - 1)) * f x) := by
        rw [hj, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_left
          (concave_jump hδ0 hδ (hM (k + n) x) (mx_le_succ F f 0 (k + n) x))
          (mul_nonneg (hσ x).le (h0 x))
        calc _ = σ x * h x * (mx F σ f 0 (k + n + 1) x ^ δ - mx F σ f 0 (k + n) x ^ δ) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have e1 : ∑ x, σ x * (h x * (mx F σ f 0 (k + n + 1) x ^ δ - mx F σ f 0 (k + n) x ^ δ)) =
          ∑ x, σ x * (h x * mx F σ f 0 (k + n + 1) x ^ δ) -
            ∑ x, σ x * (h x * mx F σ f 0 (k + n) x ^ δ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
      have e2 : ∑ x, σ x * (h x * (mx F σ f 0 k x ^ (δ - 1) -
            mx F σ f 0 (k + (n + 1)) x ^ (δ - 1)) * f x) =
          ∑ x, σ x * (h x * (mx F σ f 0 k x ^ (δ - 1) - mx F σ f 0 (k + n) x ^ (δ - 1)) * f x) -
          ∑ x, σ x * (h x * (mx F σ f 0 (k + n + 1) x ^ (δ - 1) -
            mx F σ f 0 (k + n) x ^ (δ - 1)) * f x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [show k + (n + 1) = k + n + 1 by omega]; ring
      rw [e2, mul_sub]
      rw [e1] at key
      rw [show k + (n + 1) = k + n + 1 by omega]
      linarith
  have main : avg F σ k (fun x => mx F σ f 0 (k + n) x ^ δ) z ≤
      avg F σ k (fun x => 1 / (1 - δ) * mx F σ f 0 k x ^ δ) z := by
    refine avg_le_of_sum F hσ (fun h h0 hh => (step h h0 hh n).trans ?_) z
    have hm : Meas F k fun x => h x * mx F σ f 0 k x ^ (δ - 1) := fun x y hxy => by
      simp only [hh x y hxy, hmk x y hxy]
    have b1 : ∑ x, σ x * (h x * (mx F σ f 0 k x ^ (δ - 1) -
        mx F σ f 0 (k + n) x ^ (δ - 1)) * f x) ≤ ∑ x, σ x * (h x * mx F σ f 0 k x ^ δ) := by
      calc _ ≤ ∑ x, σ x * (h x * mx F σ f 0 k x ^ (δ - 1) * f x) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (h0 x)) (hf x)) (hσ x).le
            linarith [Real.rpow_nonneg (hM (k + n) x).le (δ - 1)]
        _ = ∑ x, σ x * (h x * mx F σ f 0 k x ^ (δ - 1) * avg F σ k f x) :=
            (sum_avg F hσ hm f).symm
        _ ≤ _ := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hσ x).le
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (h0 x)
            have h5 : avg F σ k f x ≤ mx F σ f 0 k x := by
              simpa using avg_le_mx F (σ := σ) f 0 k le_rfl x
            calc _ ≤ mx F σ f 0 k x ^ (δ - 1) * mx F σ f 0 k x :=
                  mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (hM k x).le _)
              _ = _ := by rw [← Real.rpow_add_one (hM k x).ne']; congr 1; ring
    have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ δ / (1 - δ) by positivity)
    have e : ∑ x, σ x * (h x * (1 / (1 - δ) * mx F σ f 0 k x ^ δ)) =
        1 / (1 - δ) * ∑ x, σ x * (h x * mx F σ f 0 k x ^ δ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have e' : 1 / (1 - δ) = 1 + δ / (1 - δ) := by field_simp; ring
    rw [e, e', add_mul, one_mul]
    linarith
  refine main.trans (le_of_eq ?_)
  exact avg_of_meas F hσ (fun x y hxy => by simp only [hmk x y hxy]) z

/-- The localised maximal function of `w` has mean at most `K` times the mean of `w`, on every
cell. -/
def FujiiWilson (σ w : X → ℝ) (K : ℝ) : Prop :=
  ∀ j ≤ F.depth, ∀ h : X → ℝ, (∀ x, 0 ≤ h x) → Meas F j h →
    ∑ x, σ x * (h x * mx F σ w j (F.depth - j) x) ≤ K * ∑ x, σ x * (h x * w x)

theorem power_jump {ε D u v : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hu : 0 < u) (huv : u ≤ v)
    (hD : v ≤ D * u) : (v ^ ε - u ^ ε) * v ≤ ε * D * (v ^ (1 + ε) - u ^ (1 + ε)) := by
  have hv := hu.trans_le huv
  have hD0 : 0 < D := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hu.le
    linarith
  -- tangent line of the concave power
  have h1 : v ^ ε ≤ u ^ ε + ε * u ^ (ε - 1) * (v - u) := by
    have hb := rpow_one_add_le_one_add_mul_self (s := v / u - 1) (p := ε)
      (by have := div_nonneg hv.le hu.le; linarith) hε0.le hε
    rw [add_sub_cancel, Real.div_rpow hv.le hu.le, div_le_iff₀ (Real.rpow_pos_of_pos hu _)] at hb
    refine hb.trans (le_of_eq ?_)
    have : u ^ ε = u ^ (ε - 1) * u := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
    rw [this]; field_simp
  have h2 : (v - u) * u ^ ε ≤ v ^ (1 + ε) - u ^ (1 + ε) := by
    rw [Real.rpow_add hv, Real.rpow_add hu, Real.rpow_one, Real.rpow_one]
    have := Real.rpow_le_rpow hu.le huv hε0.le
    nlinarith
  have h3 : u ^ (ε - 1) * u = u ^ ε := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
  have h4 : 0 < u ^ (ε - 1) := Real.rpow_pos_of_pos hu _
  calc (v ^ ε - u ^ ε) * v ≤ (ε * u ^ (ε - 1) * (v - u)) * (D * u) :=
        mul_le_mul (by linarith) hD hv.le (by have := sub_nonneg.2 huv; positivity)
    _ = ε * D * ((v - u) * u ^ ε) := by rw [← h3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Reverse Hölder inequality.**  If the localised maximal function of `w` has mean at most `K`
times that of `w`, then `⟨w^(1+ε)⟩ ≤ 2 ⟨w⟩^(1+ε)` whenever `2 ε D K ≤ 1`. -/
theorem reverse_holder (hσ : ∀ x, 0 < σ x) {D K ε : ℝ} (hD1 : 1 ≤ D) (hD : Doubling F σ D)
    (hK0 : 0 ≤ K) (hε0 : 0 < ε) (hε : ε ≤ 1) (hεK : 2 * (ε * D * K) ≤ 1) {w : X → ℝ}
    (hw : ∀ x, 0 < w x) (hFW : FujiiWilson F σ w K) {j : ℕ} (hj : j ≤ F.depth) (z : X) :
    avg F σ j (fun x => w x ^ (1 + ε)) z ≤ 2 * avg F σ j w z ^ (1 + ε) := by
  have hw' : ∀ x, 0 ≤ w x := fun x => (hw x).le
  set M : ℕ → X → ℝ := fun n => mx F σ w j n with hM
  have hMpos : ∀ n x, 0 < M n x := fun n x =>
    (avg_pos F hσ hw' rfl (hw x)).trans_le (avg_le_mx F w j n (Nat.zero_le n) x)
  set L := F.depth - j with hL
  have hmj : Meas F j (avg F σ j w) := avg_meas F σ j w
  have main : ∀ h : X → ℝ, (∀ x, 0 ≤ h x) → Meas F j h →
      ∑ x, σ x * (h x * w x ^ (1 + ε)) ≤ ∑ x, σ x * (h x * (2 * avg F σ j w x ^ (1 + ε))) := by
    intro h h0 hh
    set Δ : ℕ → X → ℝ := fun n x => M (n + 1) x ^ ε - M n x ^ ε with hΔ
    have hΔ0 : ∀ n x, 0 ≤ Δ n x := fun n x => sub_nonneg.2
      (Real.rpow_le_rpow (hMpos n x).le (mx_le_succ F w j n x) hε0.le)
    have hhm : ∀ n, Meas F (j + n + 1) fun x => h x * Δ n x := fun n x y hxy => by
      simp only [hΔ, hM, hh x y (nested_le F (by omega) hxy), mx_meas F w j (n + 1) x y hxy,
        mx_meas F w j n x y (nested_le F (by omega) hxy)]
    -- telescoping of `M^ε`
    have tele : ∀ x, M L x ^ ε = avg F σ j w x ^ ε + ∑ n ∈ range L, Δ n x := fun x => by
      simp only [hΔ]
      rw [Finset.sum_range_sub (fun n => M n x ^ ε)]
      simp only [hM, mx]; ring
    set Y0 := ∑ x, σ x * (h x * avg F σ j w x ^ ε * w x) with hY0
    set Y := ∑ x, σ x * (h x * M L x ^ ε * w x) with hY
    set V := ∑ x, σ x * (h x * M L x ^ (1 + ε)) with hV
    have hVY : V ≤ K * Y := by
      have e1 : ∀ g : X → ℝ, ∑ x, σ x * (h x * M L x ^ ε * g x) =
          ∑ x, σ x * (h x * avg F σ j w x ^ ε * g x) +
            ∑ n ∈ range L, ∑ x, σ x * (h x * Δ n x * g x) := by
        intro g
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [tele x, mul_add, add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      have e2 : V = ∑ x, σ x * (h x * M L x ^ ε * M L x) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Real.rpow_add (hMpos L x), Real.rpow_one]; ring
      rw [e2, hY, e1, e1, mul_add, Finset.mul_sum (range L)]
      refine add_le_add ?_ (Finset.sum_le_sum fun n hn => ?_)
      · exact hFW j hj _ (fun x => mul_nonneg (h0 x) (Real.rpow_nonneg
          (avg_nonneg F hσ fun y _ => hw' y) _)) fun x y hxy => by
            simp only [hh x y hxy, hmj x y hxy]
      · have hn' : n + 1 ≤ L := Finset.mem_range.1 hn
        have h3 := hFW (j + n + 1) (by omega) _ (fun x => mul_nonneg (h0 x) (hΔ0 n x)) (hhm n)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h3
        rcases le_total (avg F σ (j + n + 1) w x) (M n x) with hc | hc
        · have : Δ n x = 0 := by
            have : M (n + 1) x = M n x := max_eq_left hc
            simp only [hΔ, this, sub_self]
          rw [this]; ring
        · have hs := mx_split F (σ := σ) w j n x (F.depth - (j + n + 1))
          rw [show n + 1 + (F.depth - (j + n + 1)) = L by omega] at hs
          have : M L x = mx F σ w (j + n + 1) (F.depth - (j + n + 1)) x := by
            change mx F σ w j L x = _
            rw [hs]
            refine max_eq_right (hc.trans ?_)
            simpa using avg_le_mx F (σ := σ) w (j + n + 1) (F.depth - (j + n + 1))
              (Nat.zero_le _) x
          rw [this]
    have hYV : Y ≤ Y0 + ε * D * V := by
      have h1 : ∀ n ≤ L, ∑ x, σ x * (h x * M n x ^ ε * w x) ≤
          Y0 + ε * D * ∑ x, σ x * (h x * (M n x ^ (1 + ε) - avg F σ j w x ^ (1 + ε))) := by
        intro n
        induction n with
        | zero => intro _; simp [hM, mx, hY0]
        | succ n ih =>
          intro hn
          have h2 := ih (by omega)
          have h3 := jump_sum F hσ (fun t => t ^ ε) w j n (hh.mono F (show j ≤ j + n + 1 by omega))
          have h4 : ∑ x, σ x * (h x * Δ n x * w x) ≤
              ε * D * ∑ x, σ x * (h x * (M (n + 1) x ^ (1 + ε) - M n x ^ (1 + ε))) := by
            refine (le_of_eq h3).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun x _ => ?_
            have hdb : M (n + 1) x ≤ D * M n x := by
              refine max_le (le_mul_of_one_le_left (hMpos n x).le hD1) ?_
              refine (avg_succ_le F hσ hD (k := j + n) (by omega) hw' x).trans ?_
              exact mul_le_mul_of_nonneg_left (avg_le_mx F w j n le_rfl x) (by linarith)
            have := mul_le_mul_of_nonneg_left
              (power_jump hε0 hε (hMpos n x) (mx_le_succ F w j n x) hdb)
              (mul_nonneg (hσ x).le (h0 x))
            calc _ = σ x * h x * ((M (n + 1) x ^ ε - M n x ^ ε) * M (n + 1) x) := by
                  simp only [hM]; ring
              _ ≤ _ := this
              _ = _ := by ring
          have e1 : ∑ x, σ x * (h x * M (n + 1) x ^ ε * w x) =
              ∑ x, σ x * (h x * M n x ^ ε * w x) + ∑ x, σ x * (h x * Δ n x * w x) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by simp only [hΔ]; ring
          have e2 : ∑ x, σ x * (h x * (M (n + 1) x ^ (1 + ε) - avg F σ j w x ^ (1 + ε))) =
              ∑ x, σ x * (h x * (M n x ^ (1 + ε) - avg F σ j w x ^ (1 + ε))) +
                ∑ x, σ x * (h x * (M (n + 1) x ^ (1 + ε) - M n x ^ (1 + ε))) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [e1, e2, mul_add]
          linarith
      refine (h1 L le_rfl).trans ?_
      have h5 : ∑ x, σ x * (h x * (M L x ^ (1 + ε) - avg F σ j w x ^ (1 + ε))) ≤ V := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (h0 x)) (hσ x).le
        linarith [Real.rpow_nonneg (avg_nonneg F hσ (k := j) (x := x) fun y _ => hw' y) (1 + ε)]
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ε * D by positivity)
      linarith
    have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun x _ => mul_nonneg (hσ x).le
      (mul_nonneg (mul_nonneg (h0 x) (Real.rpow_nonneg (hMpos L x).le _)) (hw' x))
    have hY2 : Y ≤ 2 * Y0 := by
      have h6 : ε * D * V ≤ ε * D * (K * Y) := mul_le_mul_of_nonneg_left hVY (by positivity)
      have h7 : 2 * (ε * D * K) * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right hεK hY_nonneg
      linarith
    have hYw : ∑ x, σ x * (h x * w x ^ (1 + ε)) ≤ Y := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hσ x).le
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      have hwM : w x ≤ M L x := by
        have := avg_le_mx F (σ := σ) w j L le_rfl x
        rwa [show j + L = F.depth by omega, avg_depth F hσ] at this
      calc w x ^ (1 + ε) = w x ^ ε * w x := by
            rw [Real.rpow_add (hw x), Real.rpow_one, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw' x) hwM hε0.le) (hw' x)
    have hY0' : 2 * Y0 = ∑ x, σ x * (h x * (2 * avg F σ j w x ^ (1 + ε))) := by
      have hm : Meas F j fun x => h x * avg F σ j w x ^ ε := fun x y hxy => by
        simp only [hh x y hxy, hmj x y hxy]
      rw [hY0, ← sum_avg F hσ hm w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.rpow_add (avg_pos F hσ hw' rfl (hw x)), Real.rpow_one]; ring
    rw [← hY0']
    exact hYw.trans hY2
  have := avg_le_of_sum F hσ main z
  refine this.trans (le_of_eq ?_)
  exact avg_of_meas F hσ (fun x y hxy => by simp only [hmj x y hxy]) z

/-- A scalar weight whose averages satisfy `⟨w⟩⟨1/w⟩ ≤ K` satisfies the Fujii–Wilson condition with
constant `4 K`. -/
theorem fujiiWilson_of_A2 (hσ : ∀ x, 0 < σ x) {K : ℝ} {w v : X → ℝ} (hw : ∀ x, 0 < w x)
    (hv : ∀ x, 1 / w x ≤ v x)
    (hA : ∀ k ≤ F.depth, ∀ x, avg F σ k w x * avg F σ k v x ≤ K) :
    FujiiWilson F σ w (4 * K) := by
  intro j hj h h0 hh
  set s : X → ℝ := fun x => Real.sqrt (w x) with hs
  have hs0 : ∀ x, 0 < s x := fun x => Real.sqrt_pos.2 (hw x)
  have hK : ∀ x : X, 0 ≤ K := fun x => (mul_nonneg (avg_nonneg F hσ fun y _ => (hw y).le)
    (avg_nonneg F hσ fun y _ => (by have := hw y; positivity : 0 ≤ 1 / w y).trans (hv y))).trans
      (hA j hj x)
  have h1 : ∀ k ≤ F.depth, ∀ x, avg F σ k w x ≤ K * avg F σ k s x ^ 2 := by
    intro k hk x
    set a := avg F σ k s x with ha
    have ha0 : 0 < a := avg_pos F hσ (fun y => (hs0 y).le) rfl (hs0 x)
    have h2 : 1 / a ^ 2 ≤ avg F σ k v x := by
      have h3 : avg F σ k (fun y => 3 / a ^ 2 + (-(2 / a ^ 3)) * s y) x ≤ avg F σ k v x := by
        refine avg_mono F hσ fun y _ => le_trans ?_ (hv y)
        have hy := hs0 y
        have e : w y = s y ^ 2 := (Real.sq_sqrt (hw y).le).symm
        rw [e]
        have : 1 / s y ^ 2 - (3 / a ^ 2 + (-(2 / a ^ 3)) * s y) =
            (a - s y) ^ 2 * (a + 2 * s y) / (s y ^ 2 * a ^ 3) := by field_simp; ring
        have h5 : 0 ≤ (a - s y) ^ 2 * (a + 2 * s y) / (s y ^ 2 * a ^ 3) := by positivity
        linarith
      rw [avg_add, avg_const F hσ, avg_smul, ← ha] at h3
      refine le_trans (le_of_eq ?_) h3
      field_simp; ring
    have h4 := hA k hk x
    have h5 : 0 ≤ avg F σ k w x := avg_nonneg F hσ fun y _ => (hw y).le
    have h6 : avg F σ k w x * (1 / a ^ 2) ≤ K := (mul_le_mul_of_nonneg_left h2 h5).trans h4
    rwa [mul_one_div, div_le_iff₀ (by positivity)] at h6
  have h2 : ∀ x, mx F σ w j (F.depth - j) x ≤ K * mx F σ s j (F.depth - j) x ^ (2 : ℝ) := by
    intro x
    refine mx_le F w j _ fun i hi => (h1 (j + i) (by omega) x).trans ?_
    rw [Real.rpow_two]
    have h3 := avg_le_mx F (σ := σ) s j _ hi x
    have h4 : 0 ≤ avg F σ (j + i) s x := avg_nonneg F hσ fun y _ => (hs0 y).le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 2) (hK x)
  have h3 := maximal_Lp F hσ one_lt_two (fun x => (hs0 x).le) j h0 hh (F.depth - j)
  have e : ∀ x, s x ^ (2 : ℝ) = w x := fun x => by rw [Real.rpow_two]; exact Real.sq_sqrt (hw x).le
  simp only [e] at h3
  norm_num at h3
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp
  calc _ ≤ ∑ x, σ x * (h x * (K * mx F σ s j (F.depth - j) x ^ (2 : ℝ))) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h2 x) (h0 x)) (hσ x).le
    _ = K * ∑ x, σ x * (h x * mx F σ s j (F.depth - j) x ^ (2 : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ K * (4 * ∑ x, σ x * (h x * w x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hK x0)
        simpa using h3
    _ = _ := by ring

/-- The Fujii–Wilson condition is stable under sums. -/
theorem FujiiWilson.sum (hσ : ∀ x, 0 < σ x) {ι : Type*} (s : Finset ι) {w : ι → X → ℝ} {K : ℝ}
    (hw : ∀ i ∈ s, FujiiWilson F σ (w i) K) :
    FujiiWilson F σ (fun x => ∑ i ∈ s, w i x) K := by
  intro j hj h h0 hh
  have h1 : ∀ x, mx F σ (fun x => ∑ i ∈ s, w i x) j (F.depth - j) x ≤
      ∑ i ∈ s, mx F σ (w i) j (F.depth - j) x := fun x =>
    mx_le F _ j _ fun i hi => by
      rw [avg_sum]; exact Finset.sum_le_sum fun l _ => avg_le_mx F (w l) j _ hi x
  calc _ ≤ ∑ x, σ x * (h x * ∑ i ∈ s, mx F σ (w i) j (F.depth - j) x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h1 x) (h0 x)) (hσ x).le
    _ = ∑ i ∈ s, ∑ x, σ x * (h x * mx F σ (w i) j (F.depth - j) x) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, K * ∑ x, σ x * (h x * w i x) :=
        Finset.sum_le_sum fun i hi => hw i hi j hj h h0 hh
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun x _ => by simp only [Finset.mul_sum]

end SparseMatrixBloom
