import SparseMatrixBloom.MatrixWeights
import SparseMatrixBloom.Commutators

/-!
# From matrix weights to two-weight commutator bounds and back

The block weight attached to a pair of scalar weights and a symbol, and the recovery of scalar
weighted bounds from commutators with indicators.
-/

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace SparseMatrixBloom

section algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A bound for the matrix `A₂` constant by a trace. -/
theorem qf_le_trace {A P : Matrix ι ι ℂ} (hA : A.PosDef) (hP : P.PosDef) (a : ι → ℂ) :
    qf P a ≤ (P * A).trace.re * qf A⁻¹ a := by
  obtain ⟨B, _, rfl⟩ := exists_factor hP
  obtain ⟨C, hC, rfl⟩ := exists_factor hA
  rw [inv_factor, qf_factor, qf_factor]
  set e := C⁻¹ᴴ *ᵥ a with he
  have h1 : B *ᵥ a = (B * Cᴴ) *ᵥ e := by
    rw [he, mulVec_mulVec, Matrix.mul_assoc, ← conjTranspose_mul, nonsing_inv_mul C hC,
      conjTranspose_one, Matrix.mul_one]
  have h2 : ∀ M : Matrix ι ι ℂ, nsq (M *ᵥ e) ≤ (M * Mᴴ).trace.re * nsq e := by
    intro M
    have h3 : (M * Mᴴ).trace.re = ∑ i, nsq (star (M i)) := by
      unfold Matrix.trace
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, Pi.star_apply, norm_star, Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h3, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := dot_sq_le (star (M i)) e
    rwa [star_star] at this
  rw [h1]
  refine (h2 _).trans (le_of_eq ?_)
  congr 2
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.trace_mul_comm (Bᴴ * B),
    show B * Cᴴ * (C * Bᴴ) = B * (Cᴴ * C * Bᴴ) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm B, Matrix.mul_assoc]

end algebra

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}

/-- The block weight. -/
def block (μ lam b : X → ℝ) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((μ x + b x ^ 2 * lam x : ℝ) : ℂ), ((b x * lam x : ℝ) : ℂ);
    ((b x * lam x : ℝ) : ℂ), ((lam x : ℝ) : ℂ)]

/-- The inverse of the block weight. -/
noncomputable def blockInv (μ lam b : X → ℝ) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 / μ x : ℝ) : ℂ), ((-(b x * (1 / μ x)) : ℝ) : ℂ);
    ((-(b x * (1 / μ x)) : ℝ) : ℂ), ((b x ^ 2 * (1 / μ x) + 1 / lam x : ℝ) : ℂ)]

omit [Fintype X] [DecidableEq X] in
theorem qf_block (μ lam b : X → ℝ) (x : X) (a : Fin 2 → ℂ) :
    qf (block μ lam b x) a = μ x * ‖a 0‖ ^ 2 + lam x * ‖(b x : ℂ) * a 0 + a 1‖ ^ 2 := by
  simp only [qf, block, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [Fintype X] [DecidableEq X] in
theorem qf_blockInv (μ lam b : X → ℝ) (x : X) (a : Fin 2 → ℂ) :
    qf (blockInv μ lam b x) a =
      1 / μ x * ‖a 0 - (b x : ℂ) * a 1‖ ^ 2 + 1 / lam x * ‖a 1‖ ^ 2 := by
  simp only [qf, blockInv, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

omit [Fintype X] [DecidableEq X] in
theorem block_inv {μ lam : X → ℝ} (hμ : ∀ x, 0 < μ x) (hl : ∀ x, 0 < lam x) (b : X → ℝ) (x : X) :
    (block μ lam b x)⁻¹ = blockInv μ lam b x := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 := (hμ x).ne'
  have h2 := (hl x).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [block, blockInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, ← Complex.ofReal_mul, ← Complex.ofReal_add] <;>
    norm_cast <;> field_simp <;> ring

omit [Fintype X] [DecidableEq X] in
theorem block_posDef {μ lam : X → ℝ} (hμ : ∀ x, 0 < μ x) (hl : ∀ x, 0 < lam x) (b : X → ℝ)
    (x : X) : (block μ lam b x).PosDef := by
  have hH : (block μ lam b x).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, Matrix.conjTranspose_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun a ha => ?_
  have h1 : 0 < qf (block μ lam b x) a := by
    rw [qf_block]
    have p := hμ x
    have q := hl x
    by_cases h0 : a 0 = 0
    · have h1 : a 1 ≠ 0 := fun h1 => ha (funext fun i => by fin_cases i <;> simp [h0, h1])
      have : 0 < ‖a 1‖ := norm_pos_iff.2 h1
      rw [h0]; simp only [norm_zero, mul_zero, zero_add]; positivity
    · have : 0 < ‖a 0‖ := norm_pos_iff.2 h0
      positivity
  refine Complex.pos_iff.2 ⟨h1, ?_⟩
  have := hH.im_star_dotProduct_mulVec_self a
  exact this.symm

/-- The mean of `(b - ⟨b⟩)² w` is controlled through the pointwise bound for oscillations. -/
theorem avg_osc_sq_le (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD1 : 1 ≤ D) (hD : Doubling F σ D)
    {w v η b : X → ℝ} {K B : ℝ} (hw : ScalarA2 F σ w K) (hη : ∀ x, 0 ≤ η x)
    (hv : ∀ x, η x ^ 2 * w x = v x) (hB : 0 ≤ B) (hb : BloomBMO F σ η b B) {k : ℕ}
    (hk : k ≤ F.depth) (z : X) :
    avg F σ k (fun x => osc F σ b k x ^ 2 * w x) z ≤
      (32 * D * B * K) ^ 2 * avg F σ k v z := by
  obtain ⟨S, hS, hsub, hosc⟩ := osc_le_tail F hσ hD1 hD (carleson_level F hσ k) hη hB hb
  norm_num at hS
  set h := cellInd F k z with hh
  set u : X → ℝ := fun x => h x * η x with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => mul_nonneg (cellInd_nonneg F k z x) (hη x)
  have hA := sparseOp_le F hσ (by norm_num) hS hw hu0
  have hsq := pow_le_pow_left₀ (wnorm_nonneg _ _ _) hA 2
  rw [mul_pow, wnorm_sq hσ hw.pos, wnorm_sq hσ hw.pos] at hsq
  have h1 : ∀ x, F.code k x = F.code k z → osc F σ b k x ≤ 2 * D * B * sparseOp F σ S u x := by
    intro x hx
    refine (hosc k hk x (hsub k x rfl)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold tail sparseOp
    calc _ = ∑ l ∈ Ico k (F.depth + 1), ind S l x * avg F σ l u x := by
          refine Finset.sum_congr rfl fun l hl => ?_
          congr 1
          refine avg_congr F fun y hy => ?_
          have : F.code k y = F.code k z := (nested_le F (mem_Ico.1 hl).1 hy).trans hx
          simp only [hu, hh, cellInd, ite_eq_left this, one_mul]
      _ ≤ _ := by
          rw [Finset.range_eq_Ico]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le k))
            fun l _ _ => mul_nonneg (ind_nonneg S l x) (avg_nonneg F hσ fun y _ => hu0 y)
  have hM := csum_pos F hσ k z
  have e : ∀ q : X → ℝ, avg F σ k q z = (∑ x, σ x * (h x * q x)) / csum F k σ z := fun q => by
    unfold avg
    rw [← sum_cellInd]; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hh]; ring
  rw [e, e, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hM.le
  calc _ ≤ (2 * D * B) ^ 2 * ∑ x, σ x * (w x * sparseOp F σ S u x ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hw0 := (hw.pos x).le
        by_cases hx : F.code k x = F.code k z
        · have h2 := pow_le_pow_left₀ (abs_nonneg _) (h1 x hx) 2
          have h3 : h x = 1 := ite_eq_left hx
          rw [h3, one_mul]
          calc _ ≤ σ x * ((2 * D * B * sparseOp F σ S u x) ^ 2 * w x) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hw0) (hσ x).le
            _ = _ := by ring
        · have h3 : h x = 0 := ite_eq_right hx
          rw [h3]; simp only [zero_mul, mul_zero]
          have := (hσ x).le
          positivity
    _ ≤ (2 * D * B) ^ 2 * ((4 * 4 * K) ^ 2 * ∑ x, σ x * (w x * u x ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by
        have : ∑ x, σ x * (w x * u x ^ 2) = ∑ x, σ x * (h x * v x) :=
          Finset.sum_congr rfl fun x _ => by
            have h4 : h x ^ 2 = h x := by simp only [hh, cellInd]; split_ifs <;> norm_num
            rw [← hv x]; simp only [hu]; rw [mul_pow, h4]; ring
        rw [this]; ring

/-- **The block weight is an `A₂` weight.** -/
theorem block_matrixA2 (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD1 : 1 ≤ D) (hD : Doubling F σ D)
    {μ lam b : X → ℝ} {K B : ℝ} (hμ : ScalarA2 F σ μ K) (hl : ScalarA2 F σ lam K) (hB : 0 ≤ B)
    (hb : BloomBMO F σ (fun x => √(μ x / lam x)) b B) :
    MatrixA2 F σ (block μ lam b) (2 * K + 4096 * (D * B) ^ 2 * K ^ 3) := by
  refine ⟨block_posDef hμ.pos hl.pos b, fun k hk x a => ?_⟩
  have hη : ∀ x, 0 ≤ √(μ x / lam x) := fun _ => Real.sqrt_nonneg _
  have hηsq : ∀ x, √(μ x / lam x) ^ 2 = μ x / lam x := fun x =>
    Real.sq_sqrt (div_nonneg (hμ.pos x).le (hl.pos x).le)
  have hVp : ∀ y, ((block μ lam b y)⁻¹).PosDef := fun y => (block_posDef hμ.pos hl.pos b y).inv
  refine (qf_le_trace (mavg_posDef F hσ k (block_posDef hμ.pos hl.pos b) x)
    (mavg_posDef F hσ k hVp x) a).trans (mul_le_mul_of_nonneg_right ?_
      (qf_nonneg (mavg_posDef F hσ k (block_posDef hμ.pos hl.pos b) x).inv a))
  -- the trace is an explicit combination of averages
  have entry : ∀ (W : X → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) (q : X → ℝ),
      (∀ y, W y i j = ((q y : ℝ) : ℂ)) → mavg F σ k W x i j = ((avg F σ k q x : ℝ) : ℂ) := by
    intro W i j q hq
    rw [avg_eq_sum]; unfold mavg
    rw [Matrix.sum_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun y _ => by
      rw [Matrix.smul_apply, hq y, smul_eq_mul, Complex.ofReal_mul]
  set c := avg F σ k b x with hc
  set o : X → ℝ := fun y => b y - c with ho
  have hinv : (fun y => (block μ lam b y)⁻¹) = blockInv μ lam b :=
    funext fun y => block_inv hμ.pos hl.pos b y
  have trace_eq : (mavg F σ k (fun y => (block μ lam b y)⁻¹) x * mavg F σ k (block μ lam b) x).trace.re =
      avg F σ k (fun y => 1 / μ y) x * avg F σ k (fun y => μ y + b y ^ 2 * lam y) x +
      2 * (avg F σ k (fun y => -(b y * (1 / μ y))) x * avg F σ k (fun y => b y * lam y) x) +
      avg F σ k (fun y => b y ^ 2 * (1 / μ y) + 1 / lam y) x * avg F σ k lam x := by
    rw [hinv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rw [entry (blockInv μ lam b) 0 0 (fun y => 1 / μ y) fun y => rfl,
      entry (blockInv μ lam b) 0 1 (fun y => -(b y * (1 / μ y))) fun y => rfl,
      entry (blockInv μ lam b) 1 0 (fun y => -(b y * (1 / μ y))) fun y => rfl,
      entry (blockInv μ lam b) 1 1 (fun y => b y ^ 2 * (1 / μ y) + 1 / lam y) fun y => rfl,
      entry (block μ lam b) 0 0 (fun y => μ y + b y ^ 2 * lam y) fun y => rfl,
      entry (block μ lam b) 0 1 (fun y => b y * lam y) fun y => rfl,
      entry (block μ lam b) 1 0 (fun y => b y * lam y) fun y => rfl,
      entry (block μ lam b) 1 1 lam fun y => rfl]
    norm_cast; ring
  have ex1 : ∀ q : X → ℝ, avg F σ k (fun y => b y * q y) x =
      avg F σ k (fun y => o y * q y) x + c * avg F σ k q x := fun q => by
    rw [← avg_smul, ← avg_add]; congr 1; funext y; simp only [ho]; ring
  have ex2 : ∀ q : X → ℝ, avg F σ k (fun y => b y ^ 2 * q y) x =
      avg F σ k (fun y => o y ^ 2 * q y) x + 2 * c * avg F σ k (fun y => o y * q y) x +
        c ^ 2 * avg F σ k q x := fun q => by
    rw [← avg_smul F k (2 * c), ← avg_smul F k (c ^ 2), ← avg_add, ← avg_add]; congr 1; funext y; simp only [ho]; ring
  set M := avg F σ k μ x with hM
  set M' := avg F σ k (fun y => 1 / μ y) x with hM'
  set N := avg F σ k lam x with hN
  set N' := avg F σ k (fun y => 1 / lam y) x with hN'
  set p₁ := avg F σ k (fun y => o y * lam y) x with hp₁
  set p₂ := avg F σ k (fun y => o y ^ 2 * lam y) x with hp₂
  set r₁ := avg F σ k (fun y => o y * (1 / μ y)) x with hr₁
  set r₂ := avg F σ k (fun y => o y ^ 2 * (1 / μ y)) x with hr₂
  have hvpos : ∀ y, 0 < 1 / μ y := (hμ.inv F).pos
  have hM'0 : 0 < M' := avg_pos F hσ (fun y => (hvpos y).le) rfl (hvpos x)
  have hN0 : 0 < N := avg_pos F hσ (fun y => (hl.pos y).le) rfl (hl.pos x)
  have trace_eq2 : (mavg F σ k (fun y => (block μ lam b y)⁻¹) x *
      mavg F σ k (block μ lam b) x).trace.re = M * M' + N * N' + (M' * p₂ - 2 * (r₁ * p₁) + r₂ * N) := by
    rw [trace_eq]
    have en : avg F σ k (fun y => -(b y * (1 / μ y))) x = -avg F σ k (fun y => b y * (1 / μ y)) x := by
      rw [show (fun y => -(b y * (1 / μ y))) = fun y => -1 * (b y * (1 / μ y)) from
        funext fun y => by ring, avg_smul]; ring
    rw [avg_add, avg_add, en, ex1, ex1, ex2, ex2]
    ring
  -- Cauchy–Schwarz for the mixed term
  have cs : ∀ q : X → ℝ, (∀ y, 0 < q y) → avg F σ k (fun y => o y * q y) x ^ 2 ≤
      avg F σ k (fun y => o y ^ 2 * q y) x * avg F σ k q x := by
    intro q hq
    set a1 := avg F σ k (fun y => o y * q y) x
    set a0 := avg F σ k q x
    have ha0 : 0 < a0 := avg_pos F hσ (fun y => (hq y).le) rfl (hq x)
    have h1 : 0 ≤ avg F σ k (fun y => (o y - a1 / a0) ^ 2 * q y) x :=
      avg_nonneg F hσ fun y _ => mul_nonneg (sq_nonneg _) (hq y).le
    have h2 : avg F σ k (fun y => (o y - a1 / a0) ^ 2 * q y) x =
        avg F σ k (fun y => o y ^ 2 * q y) x + (-(2 * (a1 / a0))) * a1 + (a1 / a0) ^ 2 * a0 := by
      rw [← avg_smul, ← avg_smul, ← avg_add, ← avg_add]; congr 1; funext y; ring
    rw [h2] at h1
    have h3 : avg F σ k (fun y => o y ^ 2 * q y) x + (-(2 * (a1 / a0))) * a1 + (a1 / a0) ^ 2 * a0 =
        avg F σ k (fun y => o y ^ 2 * q y) x - a1 ^ 2 / a0 := by field_simp; ring
    rw [h3, sub_nonneg, div_le_iff₀ ha0] at h1
    exact h1
  have hp20 : 0 ≤ p₂ := avg_nonneg F hσ fun y _ => mul_nonneg (sq_nonneg _) (hl.pos y).le
  have hr20 : 0 ≤ r₂ := avg_nonneg F hσ fun y _ => mul_nonneg (sq_nonneg _) (hvpos y).le
  have mixed : -(2 * (r₁ * p₁)) ≤ M' * p₂ + r₂ * N := by
    have c1 := cs lam hl.pos
    have c2 := cs (fun y => 1 / μ y) hvpos
    have h4 : (r₁ * p₁) ^ 2 ≤ (M' * p₂) * (r₂ * N) := by
      calc (r₁ * p₁) ^ 2 = r₁ ^ 2 * p₁ ^ 2 := by ring
        _ ≤ (r₂ * M') * (p₂ * N) := mul_le_mul c2 c1 (sq_nonneg _) (mul_nonneg hr20 hM'0.le)
        _ = _ := by ring
    have h5 : 0 ≤ M' * p₂ := mul_nonneg hM'0.le hp20
    have h6 : 0 ≤ r₂ * N := mul_nonneg hr20 hN0.le
    have h7 : (2 * (r₁ * p₁)) ^ 2 ≤ (M' * p₂ + r₂ * N) ^ 2 := by
      nlinarith [sq_nonneg (M' * p₂ - r₂ * N)]
    have := abs_le_of_sq_le_sq h7 (add_nonneg h5 h6)
    linarith [(abs_le.1 this).1]
  -- the two weighted oscillations
  have hoeq : ∀ y, F.code k y = F.code k x → o y ^ 2 = osc F σ b k y ^ 2 := fun y hy => by
    simp only [ho, osc, sq_abs, hc, avg_meas F σ k b y x hy]
  have hK1 := hμ.one_le F hσ x
  have w1 : p₂ ≤ (32 * D * B * K) ^ 2 * M := by
    rw [hp₂, avg_congr F (g := fun y => osc F σ b k y ^ 2 * lam y) fun y hy => by rw [hoeq y hy]]
    refine avg_osc_sq_le F hσ hD1 hD hl hη (fun y => ?_) hB hb hk x
    rw [hηsq]; have := (hl.pos y).ne'; field_simp
  have w2 : r₂ ≤ (32 * D * B * K) ^ 2 * N' := by
    rw [hr₂, avg_congr F (g := fun y => osc F σ b k y ^ 2 * (1 / μ y)) fun y hy => by
      rw [hoeq y hy]]
    refine avg_osc_sq_le F hσ hD1 hD (hμ.inv F) hη (fun y => ?_) hB hb hk x
    rw [hηsq]; have := (hμ.pos y).ne'; field_simp
  have b1 := hμ.bound k hk x
  have b2 := hl.bound k hk x
  have t1 : M' * p₂ ≤ (32 * D * B * K) ^ 2 * K := by
    calc _ ≤ M' * ((32 * D * B * K) ^ 2 * M) := mul_le_mul_of_nonneg_left w1 hM'0.le
      _ = (32 * D * B * K) ^ 2 * (M * M') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 (sq_nonneg _)
  have t2 : r₂ * N ≤ (32 * D * B * K) ^ 2 * K := by
    calc _ ≤ (32 * D * B * K) ^ 2 * N' * N := mul_le_mul_of_nonneg_right w2 hN0.le
      _ = (32 * D * B * K) ^ 2 * (N * N') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (sq_nonneg _)
  rw [trace_eq2]
  have e : 4 * ((32 * D * B * K) ^ 2 * K) = 4096 * (D * B) ^ 2 * K ^ 3 := by ring
  linarith

/-- Two-weight bounds of Bloom type for the first commutator. -/
def BloomBound (σ : X → ℝ) (L : X → X → ℂ) (χ : ℝ → ℝ) : Prop :=
  ∀ (μ lam b : X → ℝ) (K B : ℝ), ScalarA2 F σ μ K → ScalarA2 F σ lam K → 0 < B →
    BloomBMO F σ (fun x => √(μ x / lam x)) b B → ∀ f g : X → ℂ,
      ‖cform L b 1 f g‖ ≤ B * χ K *
        (wnorm σ μ (fun x => ‖f x‖) * wnorm σ (fun x => 1 / lam x) fun x => ‖g x‖)

/-- **From matrix weights to commutators.** -/
theorem bloomBound_of_matrixBound (hσ : ∀ x, 0 < σ x) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : Doubling F σ D) {L : X → X → ℂ} {ψ : ℝ → ℝ} (hL : MatrixBound F σ L (Fin 2) ψ) :
    BloomBound F σ L fun K => ψ (2 * K + 4096 * D ^ 2 * K ^ 3) := by
  intro μ lam b K B hμ hl hB hb f g
  set β : X → ℝ := fun x => B⁻¹ * b x with hβ
  have hβb : BloomBMO F σ (fun x => √(μ x / lam x)) β 1 := by
    intro k hk x
    have e : osc F σ β k = fun y => B⁻¹ * osc F σ b k y := by
      funext y
      simp only [osc, hβ, avg_smul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hB)]
    rw [e, avg_smul, one_mul, inv_mul_le_iff₀ hB]
    exact hb k hk x
  have hW := block_matrixA2 F hσ hD1 hD hμ hl zero_le_one hβb
  rw [mul_one] at hW
  have h := hL _ _ hW (fun x => ![f x, -((β x : ℝ) : ℂ) * f x])
    fun y => ![((β y : ℝ) : ℂ) * star (g y), star (g y)]
  have e1 : mform L (fun x => ![f x, -((β x : ℝ) : ℂ) * f x])
      (fun y => ![((β y : ℝ) : ℂ) * star (g y), star (g y)]) = cform L β 1 f g := by
    unfold mform cform
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_mul, Complex.conj_ofReal, Complex.conj_conj, pow_one]
    push_cast; ring
  have e2 : mnorm σ (block μ lam β) (fun x => ![f x, -((β x : ℝ) : ℂ) * f x]) =
      wnorm σ μ fun x => ‖f x‖ := by
    unfold mnorm wnorm
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => ?_)
    rw [qf_block]
    simp
  have e3 : mnorm σ (fun x => (block μ lam β x)⁻¹)
      (fun y => ![((β y : ℝ) : ℂ) * star (g y), star (g y)]) =
      wnorm σ (fun x => 1 / lam x) fun x => ‖g x‖ := by
    unfold mnorm wnorm
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => ?_)
    beta_reduce
    rw [block_inv hμ.pos hl.pos, qf_blockInv]
    simp
  have e4 : cform L b 1 f g = (B : ℂ) * cform L β 1 f g := by
    unfold cform
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ((b y - b x : ℝ) : ℂ) = (B : ℂ) * ((β y - β x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; simp only [hβ]; field_simp
    rw [this, pow_one, pow_one]; ring
  rw [e1, e2, e3] at h
  rw [e4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hB.le

open Classical in
/-- The indicator of a set, as a real function. -/
noncomputable def setInd (E : Finset X) (x : X) : ℝ := if x ∈ E then 1 else 0

/-- One-weight bounds for the commutators of order `m` with indicators. -/
def IndicatorBound (σ : X → ℝ) (L : X → X → ℂ) (m : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∀ (w : X → ℝ) (K : ℝ), ScalarA2 F σ w K → ∀ (E : Finset X) (f g : X → ℂ),
    ‖cform L (setInd E) m f g‖ ≤ χ K *
      (wnorm σ w (fun x => ‖f x‖) * wnorm σ (fun x => 1 / w x) fun x => ‖g x‖)

omit [Fintype X] in
theorem setInd_mem (E : Finset X) (x : X) : setInd E x = 0 ∨ setInd E x = 1 := by
  unfold setInd; split_ifs <;> simp

omit [DecidableEq X] in
theorem wnorm_mono (hσ : ∀ x, 0 < σ x) {w : X → ℝ} (hw : ∀ x, 0 < w x) {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : wnorm σ w f ≤ wnorm σ w g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf x) (h x) 2) (hw x).le) (hσ x).le)

omit [DecidableEq X] in
theorem wnorm_two_mul (σ w f : X → ℝ) : wnorm σ w (fun x => 2 * f x) = 2 * wnorm σ w f := by
  unfold wnorm
  rw [show (2 : ℝ) * √(∑ x, σ x * (w x * f x ^ 2)) = √4 * √(∑ x, σ x * (w x * f x ^ 2)) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], ← Real.sqrt_mul (by norm_num),
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun x _ => by ring

/-- **From Bloom bounds to indicators**, for commutators of every order. -/
theorem indicatorBound_of_bloomBound (hσ : ∀ x, 0 < σ x) {L : X → X → ℂ} {χ : ℝ → ℝ}
    (hχ : ∀ K, 0 ≤ χ K) (hL : BloomBound F σ L χ) {m : ℕ} (hm : 1 ≤ m) :
    IndicatorBound F σ L m fun K => 2 * χ K := by
  intro w K hw E f g
  have hone : ∀ x, √(w x / w x) = 1 := fun x => by rw [div_self (hw.pos x).ne', Real.sqrt_one]
  have hb : BloomBMO F σ (fun x => √(w x / w x)) (setInd E) 1 := by
    intro k hk x
    simp only [hone, avg_const F hσ, mul_one]
    rw [← avg_const F hσ k 1 x]
    refine avg_mono F hσ fun y _ => ?_
    have h0 : 0 ≤ avg F σ k (setInd E) y := avg_nonneg F hσ fun u _ => by
      rcases setInd_mem E u with h | h <;> rw [h] <;> norm_num
    have h1 : avg F σ k (setInd E) y ≤ 1 := by
      rw [← avg_const F hσ k 1 y]
      exact avg_mono F hσ fun u _ => by rcases setInd_mem E u with h | h <;> rw [h] <;> norm_num
    unfold osc
    rw [abs_le]
    rcases setInd_mem E y with h | h <;> rw [h] <;> constructor <;> linarith
  set N := wnorm σ w (fun x => ‖f x‖) * wnorm σ (fun x => 1 / w x) fun x => ‖g x‖ with hN
  -- the two off-diagonal parts
  have hpart : ∀ u v : X → ℂ, (∀ x, ‖u x‖ ≤ ‖f x‖) → (∀ x, ‖v x‖ ≤ ‖g x‖) →
      ‖cform L (setInd E) 1 u v‖ ≤ χ K * N := by
    intro u v hu hv
    have h := hL w w (setInd E) K 1 hw hw one_pos hb u v
    rw [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (wnorm_mono hσ hw.pos (fun _ => norm_nonneg _) hu)
      (wnorm_mono hσ (hw.inv F).pos (fun _ => norm_nonneg _) hv) (wnorm_nonneg _ _ _)
      (wnorm_nonneg _ _ _)) (hχ K))
  have hle : ∀ (x : X) (z : ℂ), ‖((setInd E x : ℝ) : ℂ) * z‖ ≤ ‖z‖ ∧
      ‖((1 - setInd E x : ℝ) : ℂ) * z‖ ≤ ‖z‖ := fun x z => by
    rcases setInd_mem E x with h | h <;> rw [h] <;> simp
  have e : cform L (setInd E) m f g =
      cform L (setInd E) 1 (fun x => ((1 - setInd E x : ℝ) : ℂ) * f x)
        (fun y => ((setInd E y : ℝ) : ℂ) * g y) +
      (-1) ^ (m + 1) * cform L (setInd E) 1 (fun x => ((setInd E x : ℝ) : ℂ) * f x)
        (fun y => ((1 - setInd E y : ℝ) : ℂ) * g y) := by
    unfold cform
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hm0 : m ≠ 0 := by omega
    beta_reduce
    rcases setInd_mem E x with h | h <;> rcases setInd_mem E y with h' | h' <;> rw [h, h'] <;>
      simp [hm0, pow_succ] <;> ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h1 := hpart _ _ (fun x => (hle x (f x)).2) fun y => (hle y (g y)).1
  have h2 := hpart _ _ (fun x => (hle x (f x)).1) fun y => (hle y (g y)).2
  linarith

/-- **From indicators to weighted bounds.**  The converse, by averaging over all subsets.  The
commutators do not see the diagonal of `L`, on which a bound has to be assumed. -/
theorem scalarBound_of_indicatorBound (hσ : ∀ x, 0 < σ x) {L : X → X → ℂ} {χ : ℝ → ℝ}
    (hχ : ∀ K, 0 ≤ χ K) {m : ℕ} (hL : IndicatorBound F σ L m χ) {c : ℝ}
    (hc : ∀ x, ‖L x x‖ ≤ c * σ x) : ScalarBound F σ L fun K => 4 * χ K + c := by
  classical
  intro w K hw f g
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp [form, wnorm]
  have hc0 : 0 ≤ c := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) (hσ x0)
    linarith [hc x0, norm_nonneg (L x0 x0)]
  set N := wnorm σ w (fun x => ‖f x‖) * wnorm σ (fun x => 1 / w x) fun x => ‖g x‖ with hN
  set off : ℂ := ∑ x, ∑ y, if x = y then 0 else L x y * (f x * g y) with hoff
  have hsplit : form L f g = off + ∑ x, L x x * (f x * g x) := by
    unfold form
    rw [hoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    congr 1
    rw [← Finset.sum_erase_add Finset.univ (fun y => if x = y then 0 else L x y * (f x * g y))
      (Finset.mem_univ x), ite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [ite_eq_right fun h => (Finset.ne_of_mem_erase hy) h.symm]
  have hdiag : ‖∑ x, L x x * (f x * g x)‖ ≤ c * N := by
    calc _ ≤ ∑ x, c * (σ x * (‖f x‖ * ‖g x‖)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [norm_mul, norm_mul, ← mul_assoc c]
          exact mul_le_mul_of_nonneg_right (hc x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = c * ∑ x, σ x * (‖f x‖ * ‖g x‖) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_mul_le_wnorm hσ hw.pos (hw.inv F).pos
          (fun x => mul_one_div_cancel (hw.pos x).ne') _ _) hc0
  set crd : ℂ := (Fintype.card (X → Bool) : ℂ) with hcrd
  let u : (X → Bool) → X → ℂ := fun ε x => (1 + sgn ε (some x)) * f x
  let v : (X → Bool) → X → ℂ := fun ε y => (1 - sgn ε (some y)) * g y
  let E : (X → Bool) → Finset X := fun ε => Finset.univ.filter fun x => ε x = false
  have haver : crd * off = ∑ ε, cform L (setInd (E ε)) m (u ε) (v ε) := by
    have h1 : ∀ ε x y, L x y * (((setInd (E ε) y - setInd (E ε) x : ℝ) : ℂ) ^ m * (u ε x * v ε y)) =
        (1 + sgn ε (some x)) * (1 - sgn ε (some y)) * (L x y * (f x * g y)) := by
      intro ε x y
      simp only [u, v, setInd, E, Finset.mem_filter, Finset.mem_univ, true_and, sgn]
      cases ε x <;> cases ε y <;> simp <;> ring
    unfold cform
    simp only [h1]
    rw [Finset.sum_comm, hoff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, sum_sign_product, ← hcrd]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
  have hoffle : ‖off‖ ≤ 4 * χ K * N := by
    have hs : ∀ (ε : X → Bool) x, ‖sgn ε (some x)‖ ≤ 1 := fun ε x => by
      simp only [sgn]; split_ifs <;> simp
    have hu : ∀ ε x, ‖u ε x‖ ≤ 2 * ‖f x‖ := fun ε x => by
      simp only [u]; rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one]; linarith [hs ε x]
    have hv : ∀ ε x, ‖v ε x‖ ≤ 2 * ‖g x‖ := fun ε x => by
      simp only [v]; rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one]; linarith [hs ε x]
    have h2 : ∀ ε, ‖cform L (setInd (E ε)) m (u ε) (v ε)‖ ≤ 4 * χ K * N := by
      intro ε
      have a1 := wnorm_mono hσ hw.pos (fun _ => norm_nonneg _) (hu ε)
      have a2 := wnorm_mono hσ (hw.inv F).pos (fun _ => norm_nonneg _) (hv ε)
      rw [wnorm_two_mul] at a1 a2
      refine (hL w K hw (E ε) (u ε) (v ε)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul a1 a2
        (wnorm_nonneg _ _ _) (mul_nonneg zero_le_two (wnorm_nonneg _ _ _))) (hχ K)).trans
          (le_of_eq ?_))
      rw [hN]; ring
    have h3 : (Fintype.card (X → Bool) : ℝ) * ‖off‖ ≤
        (Fintype.card (X → Bool) : ℝ) * (4 * χ K * N) := by
      calc _ = ‖crd * off‖ := by rw [norm_mul, hcrd, Complex.norm_natCast]
        _ ≤ ∑ _ε : X → Bool, 4 * χ K * N := by
            rw [haver]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ => h2 ε)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_mul_le_mul_left h3 (by exact_mod_cast Fintype.card_pos)
  rw [hsplit, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hoffle hdiag)

end SparseMatrixBloom
