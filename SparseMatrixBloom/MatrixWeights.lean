import SparseMatrixBloom.ScalarWeights

/-!
# Matrix `A₂` weights

A form which is dominated by sparse forms is bounded on matrix weighted spaces, with the power
`3/2` of the matrix `A₂` constant.  Consequently a scalar weighted bound implies a matrix weighted
bound with an explicit control.
-/

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace SparseMatrixBloom

section algebra

variable {ι : Type*} [Fintype ι]

/-- The quadratic form of a matrix. -/
def qf (M : Matrix ι ι ℂ) (a : ι → ℂ) : ℝ := (star a ⬝ᵥ (M *ᵥ a)).re

/-- The square of the Euclidean norm. -/
noncomputable def nsq (a : ι → ℂ) : ℝ := ∑ i, ‖a i‖ ^ 2

theorem nsq_nonneg (a : ι → ℂ) : 0 ≤ nsq a := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_self (a : ι → ℂ) : (star a ⬝ᵥ a).re = nsq a := by
  unfold dotProduct nsq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem dot_adjoint (M : Matrix ι ι ℂ) (a b : ι → ℂ) :
    star (M *ᵥ a) ⬝ᵥ b = star a ⬝ᵥ (Mᴴ *ᵥ b) := by
  rw [star_mulVec, dotProduct_mulVec]

theorem re_dot_comm (a b : ι → ℂ) : (star a ⬝ᵥ b).re = (star b ⬝ᵥ a).re := by
  unfold dotProduct
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem qf_factor (B : Matrix ι ι ℂ) (a : ι → ℂ) : qf (Bᴴ * B) a = nsq (B *ᵥ a) := by
  unfold qf
  rw [← mulVec_mulVec, ← dot_adjoint, dot_self]

theorem dot_sq_le (a b : ι → ℂ) : ‖star a ⬝ᵥ b‖ ^ 2 ≤ nsq a * nsq b := by
  have h1 : ‖star a ⬝ᵥ b‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

variable [DecidableEq ι]

theorem exists_factor {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    ∃ B : Matrix ι ι ℂ, IsUnit B.det ∧ M = Bᴴ * B := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ M := hM.posSemidef.nonneg
  have h1 : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg M).posSemidef.1
  have h2 : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M h0
  refine ⟨CFC.sqrt M, ?_, by rw [h1, h2]⟩
  have h3 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  rw [← h2, det_mul] at h3
  exact isUnit_of_mul_isUnit_left h3

theorem inv_factor {B : Matrix ι ι ℂ} : (Bᴴ * B)⁻¹ = (B⁻¹ᴴ)ᴴ * B⁻¹ᴴ := by
  rw [Matrix.mul_inv_rev, conjTranspose_conjTranspose, conjTranspose_nonsing_inv]

theorem qf_nonneg {M : Matrix ι ι ℂ} (hM : M.PosDef) (a : ι → ℂ) : 0 ≤ qf M a := by
  obtain ⟨B, _, rfl⟩ := exists_factor hM
  rw [qf_factor]; exact nsq_nonneg _

omit [DecidableEq ι] in
theorem qf_pos {M : Matrix ι ι ℂ} (hM : M.PosDef) {a : ι → ℂ} (ha : a ≠ 0) : 0 < qf M a :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos ha)).1

/-- The Cauchy–Schwarz inequality for a positive definite matrix and its inverse. -/
theorem dot_sq_le_qf {W : Matrix ι ι ℂ} (hW : W.PosDef) (a f : ι → ℂ) :
    ‖star a ⬝ᵥ f‖ ^ 2 ≤ qf W⁻¹ a * qf W f := by
  obtain ⟨B, hB, rfl⟩ := exists_factor hW
  rw [inv_factor, qf_factor, qf_factor]
  have e : star a ⬝ᵥ f = star (B⁻¹ᴴ *ᵥ a) ⬝ᵥ (B *ᵥ f) := by
    rw [dot_adjoint, conjTranspose_conjTranspose, mulVec_mulVec, nonsing_inv_mul B hB, one_mulVec]
  rw [e]; exact dot_sq_le _ _

theorem qf_mulVec_inv {A : Matrix ι ι ℂ} (hA : A.PosDef) (c : ι → ℂ) :
    qf A (A⁻¹ *ᵥ c) = qf A⁻¹ c := by
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  unfold qf
  rw [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec, re_dot_comm]

/-- Inversion reverses the order of positive definite matrices. -/
theorem qf_le_of_inv_le {A P : Matrix ι ι ℂ} (hA : A.PosDef) (hP : P.PosDef) {K : ℝ}
    (h : ∀ c, qf P c ≤ K * qf A⁻¹ c) (c : ι → ℂ) : qf A c ≤ K * qf P⁻¹ c := by
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have huP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
  have hs := qf_nonneg hA c
  have e1 : qf A⁻¹ (A *ᵥ c) = qf A c := by
    unfold qf
    rw [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec, re_dot_comm]
  have e2 : qf A c ≤ ‖star (A *ᵥ c) ⬝ᵥ c‖ := by
    unfold qf; rw [re_dot_comm]; exact Complex.re_le_norm _
  have h1 := dot_sq_le_qf hP.inv (A *ᵥ c) c
  rw [nonsing_inv_nonsing_inv P huP] at h1
  have h2 : qf A c ^ 2 ≤ K * qf A c * qf P⁻¹ c :=
    (pow_le_pow_left₀ hs e2 2).trans (h1.trans (mul_le_mul_of_nonneg_right
      (by have := h (A *ᵥ c); rwa [e1] at this) (qf_nonneg hP.inv c)))
  rcases hs.eq_or_lt with h0 | h0
  · by_cases hc : c = 0
    · subst hc; simp [qf]
    · exact absurd h0 (qf_pos hA hc).ne
  · refine le_of_mul_le_mul_left ?_ h0
    linarith

/-- The norm of `M f` in terms of a weight. -/
theorem nsq_mulVec_le {W : Matrix ι ι ℂ} (hW : W.PosDef) (M : Matrix ι ι ℂ) (f : ι → ℂ) :
    nsq (M *ᵥ f) ≤ (∑ i, qf W⁻¹ (star (M i))) * qf W f := by
  unfold nsq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := dot_sq_le_qf hW (star (M i)) f
  rwa [star_star] at this

end algebra

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The average of a matrix-valued function. -/
noncomputable def mavg (σ : X → ℝ) (k : ℕ) (W : X → Matrix ι ι ℂ) (x : X) : Matrix ι ι ℂ :=
  ∑ y, ((cellWeight F σ k x y : ℝ) : ℂ) • W y

omit [DecidableEq ι] in
theorem qf_mavg (k : ℕ) (W : X → Matrix ι ι ℂ) (x : X) (c : ι → ℂ) :
    qf (mavg F σ k W x) c = avg F σ k (fun y => qf (W y) c) x := by
  rw [avg_eq_sum]
  unfold qf mavg
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem mavg_meas (σ : X → ℝ) (k : ℕ) (W : X → Matrix ι ι ℂ) : Meas F k (mavg F σ k W) :=
  fun x y h => by simp only [mavg, cellWeight, h, csum_meas F k σ x y h]

omit [DecidableEq ι] in
theorem mavg_posDef (hσ : ∀ x, 0 < σ x) (k : ℕ) {W : X → Matrix ι ι ℂ} (hW : ∀ x, (W x).PosDef)
    (x : X) : (mavg F σ k W x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_
  · unfold mavg Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, (hW y).1.eq, Complex.star_def, Complex.conj_ofReal]
  · have h1 : 0 < qf (mavg F σ k W x) c := by
      rw [qf_mavg]
      exact avg_pos F hσ (fun y => (qf_pos (hW y) hc).le) rfl (qf_pos (hW x) hc)
    have h2 : star c ⬝ᵥ (mavg F σ k W x *ᵥ c) =
        ∑ y, ((cellWeight F σ k x y : ℝ) : ℂ) * (star c ⬝ᵥ (W y *ᵥ c)) := by
      unfold mavg
      rw [Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun y _ => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine Complex.pos_iff.2 ⟨h1, ?_⟩
    rw [h2, Complex.im_sum]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    rw [Complex.im_ofReal_mul, ← (Complex.pos_iff.1 ((hW y).dotProduct_mulVec_pos hc)).2, mul_zero]

/-- The matrix `A₂` condition on the cells of `F`: the matrix `⟨W⁻¹⟩` is at most `K ⟨W⟩⁻¹`. -/
structure MatrixA2 (σ : X → ℝ) (W : X → Matrix ι ι ℂ) (K : ℝ) : Prop where
  posDef : ∀ x, (W x).PosDef
  bound : ∀ k ≤ F.depth, ∀ x a,
    qf (mavg F σ k (fun y => (W y)⁻¹) x) a ≤ K * qf (mavg F σ k W x)⁻¹ a

theorem MatrixA2.inv (hσ : ∀ x, 0 < σ x) {W : X → Matrix ι ι ℂ} {K : ℝ} (h : MatrixA2 F σ W K) :
    MatrixA2 F σ (fun x => (W x)⁻¹) K := by
  refine ⟨fun x => (h.posDef x).inv, fun k hk x a => ?_⟩
  have e : (fun y => ((W y)⁻¹)⁻¹) = W := funext fun y =>
    nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (h.posDef y).isUnit)
  rw [e]
  exact qf_le_of_inv_le (mavg_posDef F hσ k h.posDef x)
    (mavg_posDef F hσ k (fun y => (h.posDef y).inv) x) (h.bound k hk x) a

/-- The scalar weights `⟨W⁻¹ c, c⟩` are `A₂` weights, uniformly in `c`. -/
theorem MatrixA2.scalar (hσ : ∀ x, 0 < σ x) {W : X → Matrix ι ι ℂ} {K : ℝ}
    (h : MatrixA2 F σ W K) {c : ι → ℂ} (hc : c ≠ 0) :
    ScalarA2 F σ (fun y => qf (W y)⁻¹ c) K := by
  refine ⟨fun y => qf_pos (h.posDef y).inv hc, fun k hk x => ?_⟩
  set A := mavg F σ k W x with hA
  have hAp : A.PosDef := mavg_posDef F hσ k h.posDef x
  set u := qf A⁻¹ c with hu
  have hu0 : 0 < u := qf_pos hAp.inv hc
  have h1 : avg F σ k (fun y => qf (W y)⁻¹ c) x ≤ K * u := by
    have := h.bound k hk x c
    rwa [qf_mavg] at this
  have h2 : avg F σ k (fun y => 1 / qf (W y)⁻¹ c) x ≤ 1 / u := by
    have h3 : avg F σ k (fun y => 1 / qf (W y)⁻¹ c) x ≤
        avg F σ k (fun y => (u ^ 2)⁻¹ * qf (W y) (A⁻¹ *ᵥ c)) x := by
      refine avg_mono F hσ fun y _ => ?_
      have h4 := dot_sq_le_qf (h.posDef y) c (A⁻¹ *ᵥ c)
      have h5 : u ^ 2 ≤ ‖star c ⬝ᵥ (A⁻¹ *ᵥ c)‖ ^ 2 :=
        pow_le_pow_left₀ hu0.le (Complex.re_le_norm _) 2
      have h6 := qf_pos (h.posDef y).inv hc
      rw [div_le_iff₀ h6, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul,
        mul_comm]
      exact h5.trans h4
    refine h3.trans (le_of_eq ?_)
    rw [avg_smul, ← qf_mavg, ← hA, qf_mulVec_inv hAp, ← hu]
    field_simp
  have h7 : 0 ≤ avg F σ k (fun y => 1 / qf (W y)⁻¹ c) x :=
    avg_nonneg F hσ fun y _ => (one_div_pos.2 (qf_pos (h.posDef y).inv hc)).le
  have h8 : 0 ≤ avg F σ k (fun y => qf (W y)⁻¹ c) x :=
    avg_nonneg F hσ fun y _ => (qf_pos (h.posDef y).inv hc).le
  calc _ ≤ K * u * (1 / u) := mul_le_mul h1 h2 h7 (h8.trans h1)
    _ = K := by field_simp

theorem MatrixA2.one_le (hσ : ∀ x, 0 < σ x) [Nonempty ι] {W : X → Matrix ι ι ℂ} {K : ℝ}
    (h : MatrixA2 F σ W K) (x : X) : 1 ≤ K :=
  (h.scalar F hσ (c := fun _ => 1) (fun h0 => one_ne_zero
    (congrFun h0 (Classical.arbitrary ι)))).one_le F hσ x

/-- The norm of `L²(W)`. -/
noncomputable def mnorm (σ : X → ℝ) (W : X → Matrix ι ι ℂ) (f : X → ι → ℂ) : ℝ :=
  √(∑ x, σ x * qf (W x) (f x))

/-- The form with matrix `L`, acting componentwise on vector-valued functions. -/
def mform (L : X → X → ℂ) (f g : X → ι → ℂ) : ℂ := ∑ x, ∑ y, L x y * (star (g y) ⬝ᵥ f x)

/-- The form with matrix `L` is bounded on `L²(W)`, with norm at most `ψ K` for every weight of
size `ι` with matrix `A₂` constant at most `K`. -/
def MatrixBound (σ : X → ℝ) (L : X → X → ℂ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : ℝ → ℝ) : Prop :=
  ∀ (W : X → Matrix ι ι ℂ) (K : ℝ), MatrixA2 F σ W K → ∀ f g : X → ι → ℂ,
    ‖mform L f g‖ ≤ ψ K * (mnorm σ W f * mnorm σ (fun x => (W x)⁻¹) g)

/-- Hölder's inequality in the form in which the reverse Hölder inequality is used. -/
theorem pavg_le_of_reverse (hσ : ∀ x, 0 < σ x) {s α : ℝ} (hs : 1 ≤ s) {k : ℕ} {x : X}
    {a p Φ : X → ℝ} (ha : ∀ y, 0 ≤ a y) (hp : ∀ y, 0 ≤ p y) (hΦ0 : ∀ y, 0 ≤ Φ y)
    (hΦ : ∀ y, F.code k y = F.code k x → Φ y ≤ √(a y) * p y) (hα : avg F σ k a x ≤ α)
    (hrev : avg F σ k (fun y => a y ^ (1 + 1 / s)) x ≤ 2 * avg F σ k a x ^ (1 + 1 / s)) :
    pavg F σ (4 * (s + 1) / (4 * s + 3)) k Φ x ≤
      √(2 * α) * pavg F σ (4 * (s + 1) / (2 * s + 3)) k p x := by
  have hs0 : 0 < s := by linarith
  set t := 4 * (s + 1) / (4 * s + 3) with ht
  set q := 4 * (s + 1) / (2 * s + 3) with hq
  have ht0 : 0 < t := by positivity
  have hq0 : 0 < q := by positivity
  have hconj : ((4 * s + 3) / (2 * s)).HolderConjugate ((4 * s + 3) / (2 * s + 3)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, ?_⟩
    field_simp; ring
  have hav0 : 0 ≤ avg F σ k a x := avg_nonneg F hσ fun y _ => ha y
  have hα0 : 0 ≤ α := hav0.trans hα
  have h1 : avg F σ k (fun y => Φ y ^ t) x ≤ avg F σ k (fun y => a y ^ (t / 2) * p y ^ t) x := by
    refine avg_mono F hσ fun y hy => ?_
    refine (Real.rpow_le_rpow (hΦ0 y) (hΦ y hy) ht0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (hp y), Real.sqrt_eq_rpow, ← Real.rpow_mul (ha y)]
    congr 2; ring
  have h2 := avg_holder F hσ hconj k (fun y => Real.rpow_nonneg (ha y) (t / 2))
    (fun y => Real.rpow_nonneg (hp y) t) x
  have e1 : ∀ y, (a y ^ (t / 2)) ^ ((4 * s + 3) / (2 * s)) = a y ^ (1 + 1 / s) := fun y => by
    rw [← Real.rpow_mul (ha y)]; congr 1; rw [ht]; field_simp; ring
  have e2 : ∀ y, (p y ^ t) ^ ((4 * s + 3) / (2 * s + 3)) = p y ^ q := fun y => by
    rw [← Real.rpow_mul (hp y)]; congr 1; rw [ht, hq]; field_simp
  simp only [e1, e2] at h2
  set Y := avg F σ k (fun y => p y ^ q) x with hY
  have hY0 : 0 ≤ Y := avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hp y) q
  set Z := avg F σ k (fun y => a y ^ (1 + 1 / s)) x with hZ
  have hZ0 : 0 ≤ Z := avg_nonneg F hσ fun y _ => Real.rpow_nonneg (ha y) _
  have h3 : pavg F σ t k Φ x ≤ (Z ^ (1 / ((4 * s + 3) / (2 * s))) *
      Y ^ (1 / ((4 * s + 3) / (2 * s + 3)))) ^ (1 / t) :=
    Real.rpow_le_rpow (avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hΦ0 y) t) (h1.trans h2)
      (by positivity)
  refine h3.trans ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hZ0 _) (Real.rpow_nonneg hY0 _), ← Real.rpow_mul hZ0,
    ← Real.rpow_mul hY0]
  have e3 : 1 / ((4 * s + 3) / (2 * s + 3)) * (1 / t) = 1 / q := by rw [ht, hq]; field_simp
  have e4 : 1 / ((4 * s + 3) / (2 * s)) * (1 / t) = 1 / (1 + 1 / s) * (1 / 2) := by
    rw [ht]; field_simp; ring
  rw [e3, e4]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY0 _)
  have h4 : Z ≤ (2 * α) ^ (1 + 1 / s) := by
    refine hrev.trans ?_
    rw [Real.mul_rpow zero_le_two hα0]
    refine mul_le_mul ?_ (Real.rpow_le_rpow hav0 hα (by positivity)) (Real.rpow_nonneg hav0 _)
      (by positivity)
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two
        (by have : 0 ≤ 1 / s := by positivity
            linarith)
  calc Z ^ (1 / (1 + 1 / s) * (1 / 2)) ≤ ((2 * α) ^ (1 + 1 / s)) ^ (1 / (1 + 1 / s) * (1 / 2)) :=
        Real.rpow_le_rpow hZ0 h4 (by positivity)
    _ = √(2 * α) := by
        rw [← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
        congr 1; field_simp

/-- Sums over sparse families of products of averages of order `q < 2`. -/
theorem sparse_pavg_le (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} {Λ : ℝ} (hΛ : 0 < Λ)
    (hS : Carleson F σ S Λ) {s : ℝ} (hs : 1 ≤ s) {p r : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hr : ∀ x, 0 ≤ r x) :
    ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x *
      (pavg F σ (4 * (s + 1) / (2 * s + 3)) k p x * pavg F σ (4 * (s + 1) / (2 * s + 3)) k r x)) ≤
      Λ * (2 * (2 * s + 3)) * (√(∑ x, σ x * p x ^ 2) * √(∑ x, σ x * r x ^ 2)) := by
  have hs0 : 0 < s := by linarith
  set q := 4 * (s + 1) / (2 * s + 3) with hq
  have hq0 : 0 < q := by positivity
  let M : (X → ℝ) → X → ℝ := fun f => mx F σ (fun y => f y ^ q) 0 F.depth
  have hM0 : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ M f x := fun f hf =>
    mx_nonneg F hσ (fun y => Real.rpow_nonneg (hf y) q) 0 _
  have h1 := hS.embed F hσ hΛ (a := fun k x => pavg F σ q k p x * pavg F σ q k r x)
    (fun k x y hxy => by simp only [pavg_meas F σ q k _ x y hxy])
    (A := fun x => M p x ^ (1 / q) * M r x ^ (1 / q))
    (fun x => mul_nonneg (Real.rpow_nonneg (hM0 p hp x) _) (Real.rpow_nonneg (hM0 r hr x) _))
    fun k hk x => by
      have a1 := avg_le_mx F (σ := σ) (fun y => p y ^ q) 0 F.depth hk x
      have b1 := avg_le_mx F (σ := σ) (fun y => r y ^ q) 0 F.depth hk x
      rw [zero_add] at a1 b1
      exact mul_le_mul
        (Real.rpow_le_rpow (avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hp y) q) a1
          (by positivity))
        (Real.rpow_le_rpow (avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hr y) q) b1
          (by positivity)) (pavg_nonneg F hσ hr x) (Real.rpow_nonneg (hM0 p hp x) _)
  refine h1.trans ?_
  set P := (2 * s + 3) / (2 * s + 2) with hP
  have hP1 : 1 < P := by rw [hP, lt_div_iff₀ (by positivity)]; linarith
  have hPP : P / (P - 1) = 2 * s + 3 := by
    rw [hP]; field_simp; ring
  have hc : (2 * s + 3) ^ P ≤ 2 * (2 * s + 3) := by
    have e : P = 1 + 1 / (2 * s + 2) := by rw [hP]; field_simp; ring
    rw [e, Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hb := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := 2 * s + 2)
      (by linarith)
    have h2 : 2 * s + 3 ≤ (2 : ℝ) ^ (2 * s + 2) := by
      have : (1 : ℝ) + 1 = 2 := by norm_num
      rw [this] at hb; linarith
    calc _ ≤ ((2 : ℝ) ^ (2 * s + 2)) ^ (1 / (2 * s + 2)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = 2 := by
          rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel (by positivity), Real.rpow_one]
  have h3 : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
      ∑ x, σ x * (M f x ^ (1 / q)) ^ 2 ≤ 2 * (2 * s + 3) * ∑ x, σ x * f x ^ 2 := by
    intro f hf
    have h4 := maximal_Lp F hσ hP1 (fun y => Real.rpow_nonneg (hf y) q) 0 (h := fun _ => 1)
      (fun _ => zero_le_one) (fun _ _ _ => rfl) F.depth
    rw [hPP] at h4
    simp only [one_mul] at h4
    have e1 : ∀ x, (f x ^ q) ^ P = f x ^ 2 := fun x => by
      rw [← Real.rpow_mul (hf x), ← Real.rpow_two]; congr 1; rw [hq, hP]; field_simp; ring
    have e2 : ∀ x, (M f x ^ (1 / q)) ^ 2 = M f x ^ P := fun x => by
      rw [← Real.rpow_two, ← Real.rpow_mul (hM0 f hf x)]; congr 1; rw [hq, hP]; field_simp; ring
    simp only [e1] at h4
    simp only [e2]
    refine h4.trans (mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg fun x _ => mul_nonneg (hσ x).le (sq_nonneg _)))
  have h5 := sum_mul_le_wnorm (w := fun _ => 1) (v := fun _ => 1) hσ (fun _ => one_pos)
    (fun _ => one_pos) (fun _ => one_mul 1) (fun x => M p x ^ (1 / q)) fun x => M r x ^ (1 / q)
  have h6 : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → wnorm σ (fun _ => 1) (fun x => M f x ^ (1 / q)) ≤
      √(2 * (2 * s + 3)) * √(∑ x, σ x * f x ^ 2) := fun f hf => by
    unfold wnorm
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    simpa only [one_mul] using h3 f hf
  rw [mul_assoc Λ]
  refine mul_le_mul_of_nonneg_left ?_ hΛ.le
  calc _ ≤ _ := h5
    _ ≤ √(2 * (2 * s + 3)) * √(∑ x, σ x * p x ^ 2) *
        (√(2 * (2 * s + 3)) * √(∑ x, σ x * r x ^ 2)) :=
        mul_le_mul (h6 p hp) (h6 r hr) (wnorm_nonneg _ _ _) (by positivity)
    _ = √(2 * (2 * s + 3)) * √(2 * (2 * s + 3)) *
        (√(∑ x, σ x * p x ^ 2) * √(∑ x, σ x * r x ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

open Classical in
/-- A factor of a positive definite matrix. -/
noncomputable def factor (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : M.PosDef then (exists_factor h).choose else 1

theorem factor_spec {M : Matrix ι ι ℂ} (h : M.PosDef) :
    IsUnit (factor M).det ∧ M = (factor M)ᴴ * factor M := by
  unfold factor; rw [dif_pos h]; exact (exists_factor h).choose_spec

/-- The order of the averages used for weights with constant `K`. -/
noncomputable def order (D K : ℝ) : ℝ := 4 * (8 * D * K + 1) / (4 * (8 * D * K) + 3)

/-- **Sparse domination implies matrix weighted bounds**, with the power `3/2` of the matrix `A₂`
constant. -/
theorem matrixBound_of_localSparse (hσ : ∀ x, 0 < σ x) [Nonempty ι] {D : ℝ} (hD1 : 1 ≤ D)
    (hD : Doubling F σ D) {L : X → X → ℂ} {W : X → Matrix ι ι ℂ} {K C Λ : ℝ} (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ) (hW : MatrixA2 F σ W K) (hL : LocalSparse F σ L (order D K) C Λ)
    (f g : X → ι → ℂ) :
    ‖mform L f g‖ ≤ 9728 * (C * Λ) * ((Fintype.card ι : ℝ) ^ 2 * D) * K ^ (3 / 2 : ℝ) *
      (mnorm σ W f * mnorm σ (fun x => (W x)⁻¹) g) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp [mform, mnorm]
  have hK1 : 1 ≤ K := hW.one_le F hσ x0
  have hDK : 1 ≤ D * K := one_le_mul_of_one_le_of_one_le hD1 hK1
  set s := 8 * D * K with hs
  have hs1 : 1 ≤ s := by rw [hs]; nlinarith
  have hs0 : 0 < s := by linarith
  have hV := hW.inv F hσ
  have hVV : ∀ y, ((W y)⁻¹)⁻¹ = W y := fun y =>
    nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hW.posDef y).isUnit)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  -- the reducing matrices
  set P : ℕ → X → Matrix ι ι ℂ := fun k => mavg F σ k fun y => (W y)⁻¹ with hP
  have hPp : ∀ k x, (P k x).PosDef := fun k x => mavg_posDef F hσ k hV.posDef x
  set B : ℕ → X → Matrix ι ι ℂ := fun k x => factor (P k x) with hB
  have hBu : ∀ k x, IsUnit (B k x).det := fun k x => (factor_spec (hPp k x)).1
  have hBP : ∀ k x, P k x = (B k x)ᴴ * B k x := fun k x => (factor_spec (hPp k x)).2
  have hBm : ∀ k, Meas F k (B k) := fun k x y h => by
    simp only [hB, hP, mavg_meas F σ k _ x y h]
  have hone : ∀ i, nsq (fun j => (1 : Matrix ι ι ℂ) j i) = 1 := fun i => by
    unfold nsq
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  set Φ : Unit → ℕ → X → ℝ := fun _ k x => √(nsq ((B k x)⁻¹ᴴ *ᵥ f x)) with hΦ
  set Ψ : Unit → ℕ → X → ℝ := fun _ k x => √(nsq (B k x *ᵥ g x)) with hΨ
  have hcomp : ∀ (v : ι → ℂ) i, ‖v i‖ ≤ √(nsq v) := fun v i => by
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have ht1 : 1 ≤ order D K := by
    unfold order; rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨S, hS, hbound⟩ := kernel_domination F hσ ht1 hC hΛ hL (J := ι) (I := Unit)
    (fun i k x => ((B k x)⁻¹ᴴ *ᵥ f x) i) (fun i k y => star ((B k y *ᵥ g y) i))
    (fun x y => star (g y) ⬝ᵥ f x)
    (fun k _ x y hxy => by
      have e : star (g y) ⬝ᵥ f x = star (B k y *ᵥ g y) ⬝ᵥ ((B k y)⁻¹ᴴ *ᵥ f x) := by
        rw [dot_adjoint, mulVec_mulVec, ← conjTranspose_mul, nonsing_inv_mul _ (hBu k y),
          conjTranspose_one, one_mulVec]
      rw [e, hBm k x y hxy]
      unfold dotProduct
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, mul_comm])
    Φ Ψ (fun _ => ()) (fun i k x => hcomp _ i) (fun i k x => by rw [norm_star]; exact hcomp _ i)
    (fun _ _ _ => Real.sqrt_nonneg _) fun _ _ _ => Real.sqrt_nonneg _
  -- the scalar weights attached to a cell
  have reverse : ∀ (U : X → Matrix ι ι ℂ), MatrixA2 F σ U K → ∀ (c : ι → ι → ℂ), (∀ i, c i ≠ 0) →
      ∀ k ≤ F.depth, ∀ x, avg F σ k (fun y => (∑ i, qf (U y)⁻¹ (c i)) ^ (1 + 1 / s)) x ≤
        2 * avg F σ k (fun y => ∑ i, qf (U y)⁻¹ (c i)) x ^ (1 + 1 / s) := by
    intro U hU c hc k hk x
    refine reverse_holder F hσ hD1 hD (K := 4 * K) (by linarith) (by positivity)
      (by rw [div_le_one hs0]; exact hs1) (le_of_eq ?_)
      (fun y => Finset.sum_pos (fun i _ => qf_pos (hU.posDef y).inv (hc i))
        Finset.univ_nonempty) ?_ hk x
    · rw [hs]; field_simp; ring
    · refine FujiiWilson.sum F hσ _ fun i _ => ?_
      have := hU.scalar F hσ (hc i)
      exact fujiiWilson_of_A2 F hσ this.pos (fun y => le_rfl) this.bound
  have hne : ∀ (M : Matrix ι ι ℂ) (v : ι → ℂ), nsq (M *ᵥ v) = 1 → v ≠ 0 := by
    rintro M v h rfl
    simp [nsq] at h
  set pf : X → ℝ := fun y => √(qf (W y) (f y)) with hpf
  set pg : X → ℝ := fun y => √(qf (W y)⁻¹ (g y)) with hpg
  have est1 : ∀ k ≤ F.depth, ∀ x, pavg F σ (order D K) k (Φ () k) x ≤
      √(2 * n) * pavg F σ (4 * (s + 1) / (2 * s + 3)) k pf x := by
    intro k hk x
    set M := (B k x)⁻¹ᴴ with hM
    have hMi : ∀ i, nsq (B k x *ᵥ star (M i)) = 1 := fun i => by
      rw [← hone i]; congr 1; funext j
      rw [← mul_nonsing_inv _ (hBu k x), Matrix.mul_apply]
      simp [mulVec, dotProduct, hM, conjTranspose_apply]
    refine pavg_le_of_reverse F hσ hs1 (a := fun y => ∑ i, qf (W y)⁻¹ (star (M i)))
      (fun y => Finset.sum_nonneg fun i _ => qf_nonneg (hW.posDef y).inv _)
      (fun y => Real.sqrt_nonneg _) (fun y => Real.sqrt_nonneg _) (fun y hy => ?_) ?_
      (reverse W hW _ (fun i => hne _ _ (hMi i)) k hk x)
    · simp only [hΦ, hpf]
      rw [hBm k y x hy, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ =>
        qf_nonneg (hW.posDef y).inv _)]
      exact Real.sqrt_le_sqrt (nsq_mulVec_le (hW.posDef y) M (f y))
    · rw [avg_sum]
      simp only [← qf_mavg]
      change ∑ i, qf (P k x) (star (M i)) ≤ n
      rw [hBP k x]
      simp only [qf_factor, hMi]
      simp [hn]
  have est2 : ∀ k ≤ F.depth, ∀ x, pavg F σ (order D K) k (Ψ () k) x ≤
      √(2 * (n * K)) * pavg F σ (4 * (s + 1) / (2 * s + 3)) k pg x := by
    intro k hk x
    have hMi : ∀ i, nsq ((B k x)⁻¹ᴴ *ᵥ star (B k x i)) = 1 := fun i => by
      rw [← hone i]
      unfold nsq
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : ((B k x)⁻¹ᴴ *ᵥ star (B k x i)) j = star ((1 : Matrix ι ι ℂ) i j) := by
        rw [← mul_nonsing_inv _ (hBu k x), Matrix.mul_apply, star_sum]
        simp only [mulVec, dotProduct, conjTranspose_apply, Pi.star_apply, star_mul']
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [e, norm_star]
      by_cases hij : i = j
      · subst hij; rfl
      · beta_reduce; rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
    have hrev := reverse _ hV (fun i => star (B k x i)) (fun i => hne _ _ (hMi i)) k hk x
    simp only [hVV] at hrev
    refine pavg_le_of_reverse F hσ hs1 (a := fun y => ∑ i, qf (W y) (star (B k x i)))
      (fun y => Finset.sum_nonneg fun i _ => qf_nonneg (hW.posDef y) _)
      (fun y => Real.sqrt_nonneg _) (fun y => Real.sqrt_nonneg _) (fun y hy => ?_) ?_ hrev
    · simp only [hΨ, hpg]
      rw [hBm k y x hy, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => qf_nonneg (hW.posDef y) _)]
      have := nsq_mulVec_le (hV.posDef y) (B k x) (g y)
      rw [hVV] at this
      exact Real.sqrt_le_sqrt this
    · rw [avg_sum]
      simp only [← qf_mavg]
      calc _ ≤ ∑ i : ι, K * qf (P k x)⁻¹ (star (B k x i)) := Finset.sum_le_sum fun i _ =>
            qf_le_of_inv_le (mavg_posDef F hσ k hW.posDef x) (hPp k x) (hW.bound k hk x) _
        _ = n * K := by
            rw [hBP k x, inv_factor]
            simp only [qf_factor, hMi]
            simp [hn]
  have hsum := sparse_pavg_le F hσ two_pos hS hs1 (p := pf) (r := pg)
    (fun _ => Real.sqrt_nonneg _) fun _ => Real.sqrt_nonneg _
  have ef : √(∑ x, σ x * pf x ^ 2) = mnorm σ W f := by
    unfold mnorm; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hpf, Real.sq_sqrt (qf_nonneg (hW.posDef x) _)]
  have eg : √(∑ x, σ x * pg x ^ 2) = mnorm σ (fun x => (W x)⁻¹) g := by
    unfold mnorm; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hpg, Real.sq_sqrt (qf_nonneg (hV.posDef x) _)]
  rw [ef, eg] at hsum
  set E := mnorm σ W f * mnorm σ (fun x => (W x)⁻¹) g with hE
  have hE0 : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hroot : √(2 * n) * √(2 * (n * K)) = 2 * n * √K := by
    rw [← Real.sqrt_mul (by positivity), show 2 * n * (2 * (n * K)) = (2 * n) ^ 2 * K by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hpow : K ^ (3 / 2 : ℝ) = K * √K := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
  have hsumeq : ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x * ∑ _i : ι,
      pavg F σ (order D K) k (Φ () k) x * pavg F σ (order D K) k (Ψ () k) x) = n *
      ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x *
        (pavg F σ (order D K) k (Φ () k) x * pavg F σ (order D K) k (Ψ () k) x)) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by rw [hn]; ring
  set T := ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x *
    (pavg F σ (order D K) k (Φ () k) x * pavg F σ (order D K) k (Ψ () k) x)) with hT
  set Q := ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x *
    (pavg F σ (4 * (s + 1) / (2 * s + 3)) k pf x *
      pavg F σ (4 * (s + 1) / (2 * s + 3)) k pg x)) with hQ
  have hTQ : T ≤ 2 * n * √K * Q := by
    rw [hT, hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hk' : k ≤ F.depth := by have := mem_range.1 hk; omega
    have h1 := mul_le_mul (est1 k hk' x) (est2 k hk' x)
      (pavg_nonneg F hσ (fun _ => Real.sqrt_nonneg _) x)
      (mul_nonneg (Real.sqrt_nonneg _) (pavg_nonneg F hσ (fun _ => Real.sqrt_nonneg _) x))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hσ x).le (ind_nonneg S k x))
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
    rw [← hroot]; ring
  have hs19 : 2 * s + 3 ≤ 19 * (D * K) := by rw [hs]; linarith
  have hQE : Q ≤ 76 * (D * K) * E := by
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hE0)
    linarith
  have hCΛ : 0 ≤ C * Λ := mul_nonneg hC hΛ
  rw [hsumeq] at hbound
  calc ‖mform L f g‖ ≤ 64 * (Fintype.card Unit : ℝ) ^ 2 * C * Λ * (n * T) := hbound
    _ = 64 * (C * Λ) * n * T := by simp; ring
    _ ≤ 64 * (C * Λ) * n * (2 * n * √K * (76 * (D * K) * E)) :=
        mul_le_mul_of_nonneg_left (hTQ.trans (mul_le_mul_of_nonneg_left hQE (by positivity)))
          (by positivity)
    _ = _ := by rw [hpow]; ring

/-- The parameter at which the scalar bound is used. -/
theorem order_conj {D K : ℝ} (hDK : 0 < D * K) :
    order D K / (order D K - 1) = 4 * (8 * D * K + 1) := by
  have h : 0 < 4 * (8 * D * K) + 3 := by nlinarith
  have e : order D K - 1 = 1 / (4 * (8 * D * K) + 3) := by
    unfold order; rw [div_sub_one h.ne']; congr 1; ring
  rw [e]; unfold order
  rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h.ne']

/-- **From scalar to matrix weights.**  If the form with matrix `L` is bounded on `L²(w)` with norm
at most `φ [w]`, then it is bounded on `L²(W)` with an explicit control of the norm. -/
theorem matrixBound_of_scalarBound (hσ : ∀ x, 0 < σ x) [Nonempty ι] {D : ℝ} (hD1 : 1 ≤ D)
    (hD : Doubling F σ D) {L : X → X → ℂ} {φ : ℝ → ℝ} (hφ : ∀ K, 0 ≤ φ K)
    (hL : ScalarBound F σ L φ) :
    MatrixBound F σ L ι fun K => 155648 * ((Fintype.card ι : ℝ) ^ 2 * D) * K ^ (3 / 2 : ℝ) *
      φ (16 * (8 * D * K + 1) ^ 2) := by
  intro W K hW f g
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp [mform, mnorm]
  have hK1 : 1 ≤ K := hW.one_le F hσ x0
  have hDK : 1 ≤ D * K := one_le_mul_of_one_le_of_one_le hD1 hK1
  have ht : 1 < order D K := by
    unfold order; rw [lt_div_iff₀ (by nlinarith)]; linarith
  have h1 := localSparse_of_scalarBound F hσ hL ht (hφ _)
  rw [order_conj (by linarith), show (4 * (8 * D * K + 1)) ^ 2 = 16 * (8 * D * K + 1) ^ 2 by ring]
    at h1
  have h2 := matrixBound_of_localSparse F hσ hD1 hD (mul_nonneg (by norm_num) (hφ _))
    (by norm_num) hW h1 f g
  refine h2.trans (le_of_eq ?_)
  ring

end SparseMatrixBloom
