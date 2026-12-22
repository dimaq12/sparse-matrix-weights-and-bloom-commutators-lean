import SparseMatrixBloom.Stopping

/-!
# Domination of kernels by sparse forms

A bilinear form is given by its matrix `L`.  If the form is dominated by sparse forms, locally on
every cell, then so is every sum `∑ L(x,y) K(x,y)` in which, on every cell `Q`, the kernel `K` can
be written as `∑ᵢ Fᵢ(x) Gᵢ(y)` with functions depending on `Q`.
-/

open Finset

namespace SparseMatrixBloom

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}

/-- The normalised `L^t` average. -/
noncomputable def pavg (σ : X → ℝ) (t : ℝ) (k : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  avg F σ k (fun y => f y ^ t) x ^ (1 / t)

theorem pavg_nonneg (hσ : ∀ x, 0 < σ x) {t : ℝ} {k : ℕ} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ pavg F σ t k f x :=
  Real.rpow_nonneg (avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hf y) t) _

theorem pavg_meas (σ : X → ℝ) (t : ℝ) (k : ℕ) (f : X → ℝ) : Meas F k (pavg F σ t k f) :=
  fun x y h => by simp only [pavg, avg_meas F σ k _ x y h]

theorem pavg_one (k : ℕ) (f : X → ℝ) (x : X) : pavg F σ 1 k f x = avg F σ k f x := by
  simp [pavg]

theorem pavg_mono (hσ : ∀ x, 0 < σ x) {t : ℝ} (ht : 0 < t) {k : ℕ} {f g : X → ℝ} {x : X}
    (hf : ∀ y, 0 ≤ f y) (h : ∀ y, F.code k y = F.code k x → f y ≤ g y) :
    pavg F σ t k f x ≤ pavg F σ t k g x :=
  Real.rpow_le_rpow (avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hf y) t)
    (avg_mono F hσ fun y hy => Real.rpow_le_rpow (hf y) (h y hy) ht.le) (by positivity)

theorem pavg_smul (hσ : ∀ x, 0 < σ x) {t : ℝ} (ht : 0 < t) {k : ℕ} {f : X → ℝ} {x : X} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ y, 0 ≤ f y) :
    pavg F σ t k (fun y => c * f y) x = c * pavg F σ t k f x := by
  unfold pavg
  have : (fun y => (c * f y) ^ t) = fun y => c ^ t * f y ^ t :=
    funext fun y => Real.mul_rpow hc (hf y)
  rw [this, avg_smul, Real.mul_rpow (Real.rpow_nonneg hc t)
    (avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hf y) t), ← Real.rpow_mul hc,
    mul_one_div_cancel ht.ne', Real.rpow_one]

/-- Jensen's inequality. -/
theorem avg_le_pavg (hσ : ∀ x, 0 < σ x) {t : ℝ} (ht : 1 ≤ t) {k : ℕ} {f : X → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : X) : avg F σ k f x ≤ pavg F σ t k f x := by
  rcases ht.eq_or_lt with rfl | ht1
  · rw [pavg_one]
  have hq : t.HolderConjugate (t / (t - 1)) := by
    have : t - 1 ≠ 0 := by linarith
    rw [Real.holderConjugate_iff]; refine ⟨ht1, ?_⟩; field_simp; ring
  have := avg_holder F hσ hq k hf (g := fun _ => 1) (fun _ => zero_le_one) x
  simpa [avg_const F hσ, pavg] using this

/-- The indicator of the cell of level `j` containing `z`. -/
def cellInd (j : ℕ) (z x : X) : ℝ := if F.code j x = F.code j z then 1 else 0

omit [Fintype X] in
theorem cellInd_nonneg (j : ℕ) (z x : X) : 0 ≤ cellInd F j z x := by
  unfold cellInd; split_ifs <;> norm_num

omit [Fintype X] in
theorem cellInd_meas (j : ℕ) (z : X) : Meas F j (cellInd F j z) := fun x y h => by
  simp only [cellInd, h]

theorem sum_cellInd (j : ℕ) (z : X) (g : X → ℝ) :
    ∑ x, g x * cellInd F j z x = csum F j g z := by
  unfold cellInd csum
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- The bilinear form with matrix `L`. -/
def form (L : X → X → ℂ) (f g : X → ℂ) : ℂ := ∑ x, ∑ y, L x y * (f x * g y)

/-- The form with matrix `L` is dominated by sparse forms, locally on every cell. -/
def LocalSparse (σ : X → ℝ) (L : X → X → ℂ) (t C Λ : ℝ) : Prop :=
  ∀ j ≤ F.depth, ∀ z : X, ∀ f g : X → ℂ, (∀ x, F.code j x ≠ F.code j z → f x = 0) →
    (∀ x, F.code j x ≠ F.code j z → g x = 0) →
    ∃ S : ℕ → X → Prop, Carleson F σ S Λ ∧
      ‖form L f g‖ ≤ C * ∑ k ∈ Icc j F.depth, ∑ x, σ x * (cellInd F j z x * (ind S k x *
        (pavg F σ t k (fun y => ‖f y‖) x * pavg F σ t k (fun y => ‖g y‖) x)))

section signs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A random sign attached to a label; the empty label has sign `0`. -/
def sgn (ε : α → Bool) : Option α → ℂ
  | none => 0
  | some a => if ε a then 1 else -1

theorem sum_sgn (a : α) : ∑ ε : α → Bool, sgn ε (some a) = 0 := by
  let flip : (α → Bool) ≃ (α → Bool) :=
    { toFun := fun ε => Function.update ε a (!ε a)
      invFun := fun ε => Function.update ε a (!ε a)
      left_inv := fun ε => by simp
      right_inv := fun ε => by simp }
  have h := Equiv.sum_comp flip fun ε => sgn ε (some a)
  have h2 : ∀ ε, sgn (flip ε) (some a) = -sgn ε (some a) := fun ε => by
    simp only [sgn, flip, Equiv.coe_fn_mk, Function.update_self]
    cases ε a <;> simp
  simp only [h2, Finset.sum_neg_distrib] at h
  exact self_eq_neg.1 h.symm

theorem sum_sgn_mul {a b : α} (hab : a ≠ b) :
    ∑ ε : α → Bool, sgn ε (some a) * sgn ε (some b) = 0 := by
  let flip : (α → Bool) ≃ (α → Bool) :=
    { toFun := fun ε => Function.update ε a (!ε a)
      invFun := fun ε => Function.update ε a (!ε a)
      left_inv := fun ε => by simp
      right_inv := fun ε => by simp }
  have h := Equiv.sum_comp flip fun ε => sgn ε (some a) * sgn ε (some b)
  have h2 : ∀ ε, sgn (flip ε) (some a) * sgn (flip ε) (some b) =
      -(sgn ε (some a) * sgn ε (some b)) := fun ε => by
    simp only [sgn, flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hab.symm]
    cases ε a <;> cases ε b <;> simp
  simp only [h2, Finset.sum_neg_distrib] at h
  exact self_eq_neg.1 h.symm

/-- The expectation of `(1 + ε_a)(1 - ε_b)`. -/
theorem sum_sign_product (a b : Option α) :
    ∑ ε : α → Bool, (1 + sgn ε a) * (1 - sgn ε b) =
      (Fintype.card (α → Bool) : ℂ) * if a = b ∧ a ≠ none then 0 else 1 := by
  have e : ∑ ε : α → Bool, (1 + sgn ε a) * (1 - sgn ε b) = (Fintype.card (α → Bool) : ℂ) +
      ∑ ε : α → Bool, sgn ε a - ∑ ε : α → Bool, sgn ε b - ∑ ε : α → Bool, sgn ε a * sgn ε b := by
    have : ∀ ε : α → Bool, (1 + sgn ε a) * (1 - sgn ε b) =
        1 + sgn ε a - sgn ε b - sgn ε a * sgn ε b := fun ε => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [e]
  rcases a with _ | a <;> rcases b with _ | b
  · simp [sgn]
  · have := sum_sgn b; simp only [this]; simp [sgn]
  · have := sum_sgn a; simp only [this]; simp [sgn]
  · rw [sum_sgn a, sum_sgn b]
    by_cases hab : a = b
    · subst hab
      have : ∀ ε : α → Bool, sgn ε (some a) * sgn ε (some a) = 1 := fun ε => by
        simp only [sgn]; split_ifs <;> norm_num
      simp only [this]; simp
    · rw [sum_sgn_mul hab]; simp [hab]

end signs

/-- **Domination of kernels.** -/
theorem kernel_domination (hσ : ∀ x, 0 < σ x) {L : X → X → ℂ} {t C Λ : ℝ} (ht : 1 ≤ t)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hL : LocalSparse F σ L t C Λ) {J I : Type*} [Fintype J] [Fintype I]
    [Nonempty I] (f g : J → ℕ → X → ℂ) (K : X → X → ℂ)
    (hK : ∀ k ≤ F.depth, ∀ x y, F.code k x = F.code k y → ∑ i, f i k x * g i k y = K x y)
    (Φ Ψ : I → ℕ → X → ℝ) (e : J → I) (hf : ∀ i k x, ‖f i k x‖ ≤ Φ (e i) k x)
    (hg : ∀ i k x, ‖g i k x‖ ≤ Ψ (e i) k x) (hΦ : ∀ i k x, 0 ≤ Φ i k x)
    (hΨ : ∀ i k x, 0 ≤ Ψ i k x) :
    ∃ S : ℕ → X → Prop, Carleson F σ S 2 ∧
      ‖∑ x, ∑ y, L x y * K x y‖ ≤ 64 * (Fintype.card I : ℝ) ^ 2 * C * Λ *
        ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x *
          ∑ i, pavg F σ t k (Φ (e i) k) x * pavg F σ t k (Ψ (e i) k) x) := by
  classical
  set N := F.depth with hN
  have ht0 : 0 < t := by linarith
  set lam : ℝ := 4 * Fintype.card I with hlam
  have hcard : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hlam1 : 1 ≤ lam := by rw [hlam]; linarith
  let H : I ⊕ I → ℕ → X → ℝ :=
    Sum.elim (fun i k x => Φ i k x ^ t) fun i k x => Ψ i k x ^ t
  have hH : ∀ i k x, 0 ≤ H i k x := by
    rintro (i | i) k x
    · exact Real.rpow_nonneg (hΦ i k x) t
    · exact Real.rpow_nonneg (hΨ i k x) t
  set S := Stop F σ (fun _ _ => False) H lam with hS
  have hcar : Carleson F σ S 2 := by
    have := stop_carleson F (fun _ _ => False) H lam hσ
      (by rw [Fintype.card_sum, hlam]; push_cast; linarith) (by linarith) hH (carleson_empty F σ)
    simpa using this
  have hSm := hcar.meas
  refine ⟨S, hcar, ?_⟩
  let same : ℕ → X → X → Prop := fun k x y =>
    ∃ l, k < l ∧ l ≤ N ∧ S l x ∧ F.code l x = F.code l y
  -- every pair of points is separated below exactly one selected cell
  have once : ∀ x y, ∑ k ∈ range (N + 1),
      (if F.code k x = F.code k y ∧ S k x ∧ ¬ same k x y then (1 : ℂ) else 0) = 1 := by
    intro x y
    set A := (range (N + 1)).filter fun l => S l x ∧ F.code l x = F.code l y with hA
    have hne : A.Nonempty := ⟨0, by
      simp only [hA, mem_filter, mem_range]
      exact ⟨by omega, rfl, F.top x y⟩⟩
    have hmax := A.max'_mem hne
    rw [Finset.sum_eq_single (A.max' hne)]
    · rw [ite_eq_left]
      have h1 := (mem_filter.1 hmax).2
      refine ⟨h1.2, h1.1, ?_⟩
      rintro ⟨l, hl1, hl2, hl3, hl4⟩
      have := A.le_max' l (mem_filter.2 ⟨mem_range.2 (by omega), hl3, hl4⟩)
      omega
    · intro k hk hkne
      refine ite_eq_right ?_
      rintro ⟨h1, h2, h3⟩
      have h4 := A.le_max' k (mem_filter.2 ⟨hk, h2, h1⟩)
      have h5 := mem_filter.1 hmax
      exact h3 ⟨A.max' hne, by omega, by have := mem_range.1 h5.1; omega, h5.2.1, h5.2.2⟩
    · intro h; exact absurd (mem_filter.1 hmax).1 h
  let T : ℕ → X → ℂ := fun k z => ∑ x, ∑ y,
    if F.code k x = F.code k z ∧ F.code k y = F.code k z ∧ ¬ same k x y then L x y * K x y else 0
  -- the estimate on one selected cell
  have local_bound : ∀ k ≤ N, ∀ z, S k z → ‖T k z‖ ≤ csum F k σ z * (64 * (Fintype.card I : ℝ) ^ 2
      * C * Λ * ∑ i, pavg F σ t k (Φ (e i) k) z * pavg F σ t k (Ψ (e i) k) z) := by
    intro k hk z hSz
    let P : X → ℕ → Prop := fun x l => k < l ∧ l ≤ N ∧ S l x
    let ch : X → Option (Fin (N + 1) × X) := fun x =>
      if h : ∃ l, P x l then
        some (⟨Nat.find h, by have := (Nat.find_spec h).2.1; omega⟩, F.code (Nat.find h) x)
      else none
    have hPiff : ∀ {x y l}, F.code l x = F.code l y → ∀ l' ≤ l, (P x l' ↔ P y l') := by
      intro x y l hxy l' hl'
      exact and_congr_right fun _ => and_congr_right fun _ =>
        iff_of_eq (hSm l' x y (nested_le F hl' hxy))
    -- points which have a selected ancestor in common have the same label
    have hch : ∀ {x y l}, F.code l x = F.code l y → P x l → ch x = ch y ∧ ch x ≠ none := by
      intro x y l hxy hl
      have hx : ∃ l, P x l := ⟨l, hl⟩
      have hy : ∃ l, P y l := ⟨l, (hPiff hxy l le_rfl).1 hl⟩
      have h1 : Nat.find hx ≤ l := Nat.find_min' hx hl
      have h2 : Nat.find hy ≤ l := Nat.find_min' hy ((hPiff hxy l le_rfl).1 hl)
      have h3 : Nat.find hx = Nat.find hy := le_antisymm
        (Nat.find_min' hx ((hPiff hxy _ h2).2 (Nat.find_spec hy)))
        (Nat.find_min' hy ((hPiff hxy _ h1).1 (Nat.find_spec hx)))
      refine ⟨?_, by simp only [ch, dif_pos hx]; exact Option.some_ne_none _⟩
      simp only [ch, dif_pos hx, dif_pos hy]
      have h4 : F.code (Nat.find hy) x = F.code (Nat.find hy) y := nested_le F h2 hxy
      simp only [h3, h4]
    have hsame : ∀ x y, same k x y ↔ (ch x = ch y ∧ ch x ≠ none) := by
      intro x y
      constructor
      · rintro ⟨l, h1, h2, h3, h4⟩; exact hch h4 ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2⟩
        have hx : ∃ l, P x l := by
          by_contra hn; exact h2 (by simp only [ch, dif_neg hn])
        have hy : ∃ l, P y l := by
          by_contra hn; rw [h1] at h2; exact h2 (by simp only [ch, dif_neg hn])
        simp only [ch, dif_pos hx, dif_pos hy, Option.some.injEq, Prod.mk.injEq,
          Fin.mk.injEq] at h1
        obtain ⟨p1, p2, p3⟩ := Nat.find_spec hx
        exact ⟨Nat.find hx, p1, p2, p3, by rw [h1.2, h1.1]⟩
    set crd : ℂ := (Fintype.card (Fin (N + 1) × X → Bool) : ℂ) with hcrd
    let u : (Fin (N + 1) × X → Bool) → J → X → ℂ := fun ε i x =>
      if F.code k x = F.code k z then (1 + sgn ε (ch x)) * f i k x else 0
    let v : (Fin (N + 1) × X → Bool) → J → X → ℂ := fun ε i y =>
      if F.code k y = F.code k z then (1 - sgn ε (ch y)) * g i k y else 0
    have average : crd * T k z = ∑ ε, ∑ i, form L (u ε i) (v ε i) := by
      have h1 : ∀ x y, ∑ ε, ∑ i, L x y * (u ε i x * v ε i y) = crd *
          if F.code k x = F.code k z ∧ F.code k y = F.code k z ∧ ¬ same k x y then
            L x y * K x y else 0 := by
        intro x y
        by_cases hx : F.code k x = F.code k z
        swap
        · simp [u, hx]
        by_cases hy : F.code k y = F.code k z
        swap
        · simp [v, hy]
        have h2 : ∀ ε, ∑ i, L x y * (u ε i x * v ε i y) =
            L x y * K x y * ((1 + sgn ε (ch x)) * (1 - sgn ε (ch y))) := by
          intro ε
          rw [← hK k hk x y (hx.trans hy.symm), Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [u, v, ite_eq_left hx, ite_eq_left hy]; ring
        simp only [h2]
        rw [← Finset.mul_sum, sum_sign_product, ← hcrd]
        simp only [← hsame, hx, hy, true_and]
        split_ifs <;> ring
      calc crd * T k z = ∑ x, ∑ y, ∑ ε, ∑ i, L x y * (u ε i x * v ε i y) := by
            simp only [T, Finset.mul_sum, h1]
        _ = _ := by
            unfold form
            rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ε _ => ?_
            rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    -- the averages on the cells which are not contained in a selected child
    have hsg : ∀ (ε : Fin (N + 1) × X → Bool) a, ‖sgn ε a‖ ≤ 1 := by
      intro ε a
      rcases a with _ | a
      · simp [sgn]
      · simp only [sgn]; split_ifs <;> simp
    have piece : ∀ ε i, ‖form L (u ε i) (v ε i)‖ ≤ csum F k σ z * (64 * (Fintype.card I : ℝ) ^ 2 *
        C * Λ * (pavg F σ t k (Φ (e i) k) z * pavg F σ t k (Ψ (e i) k) z)) := by
      intro ε i
      set a := pavg F σ t k (Φ (e i) k) z with ha
      set b := pavg F σ t k (Ψ (e i) k) z with hb
      have ha0 : 0 ≤ a := pavg_nonneg F hσ (hΦ _ k) z
      have hb0 : 0 ≤ b := pavg_nonneg F hσ (hΨ _ k) z
      obtain ⟨S', hS', hbd⟩ := hL k hk z (u ε i) (v ε i) (fun x hx => ite_eq_right hx)
        fun x hx => ite_eq_right hx
      have hu : ∀ x, ‖u ε i x‖ ≤ 2 * Φ (e i) k x := by
        intro x
        simp only [u]
        split_ifs
        · rw [norm_mul]
          refine mul_le_mul ?_ (hf i k x) (norm_nonneg _) (by norm_num)
          refine (norm_add_le _ _).trans ?_
          rw [norm_one]; linarith [hsg ε (ch x)]
        · rw [norm_zero]; exact mul_nonneg zero_le_two (hΦ _ k x)
      have hv : ∀ x, ‖v ε i x‖ ≤ 2 * Ψ (e i) k x := by
        intro x
        simp only [v]
        split_ifs
        · rw [norm_mul]
          refine mul_le_mul ?_ (hg i k x) (norm_nonneg _) (by norm_num)
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]; linarith [hsg ε (ch x)]
        · rw [norm_zero]; exact mul_nonneg zero_le_two (hΨ _ k x)
      have key : ∀ l ∈ Icc k N, ∀ x, F.code k x = F.code k z →
          pavg F σ t l (fun y => ‖u ε i y‖) x * pavg F σ t l (fun y => ‖v ε i y‖) x ≤
            4 * lam ^ 2 * (a * b) := by
        intro l hl x hx
        rw [mem_Icc] at hl
        have hpu : 0 ≤ pavg F σ t l (fun y => ‖u ε i y‖) x := pavg_nonneg F hσ (fun _ => norm_nonneg _) x
        have hpv : 0 ≤ pavg F σ t l (fun y => ‖v ε i y‖) x := pavg_nonneg F hσ (fun _ => norm_nonneg _) x
        have hR : 0 ≤ 4 * lam ^ 2 * (a * b) := by positivity
        by_cases hsel : ∃ l' ≤ l, P x l'
        · obtain ⟨l', hl', hPl'⟩ := hsel
          have hconst : ∀ y, F.code l y = F.code l x → ch y = ch x := fun y hy =>
            ((hch (nested_le F hl' hy.symm) hPl').1).symm
          have hnn : ch x ≠ none := (hch rfl hPl').2
          have hz : ∀ (q : X → ℂ), (∀ y, F.code l y = F.code l x → q y = 0) →
              pavg F σ t l (fun y => ‖q y‖) x = 0 := by
            intro q hq
            unfold pavg
            rw [avg_congr F (g := fun _ => 0) fun y hy => by
              simp only [hq y hy, norm_zero, Real.zero_rpow ht0.ne'], avg_const F hσ,
              Real.zero_rpow (by positivity)]
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hnn
          by_cases hs : ε c = true
          · rw [hz (v ε i) fun y hy => by
              have e1 : sgn ε (ch y) = 1 := by rw [hconst y hy, hc]; exact ite_eq_left hs
              simp only [v, e1]; split_ifs <;> simp, mul_zero]
            exact hR
          · rw [hz (u ε i) fun y hy => by
              have e1 : sgn ε (ch y) = -1 := by rw [hconst y hy, hc]; exact ite_eq_right hs
              simp only [u, e1]; split_ifs <;> simp, zero_mul]
            exact hR
        · have hpar : par F σ (fun _ _ => False) H lam l x = k := by
            have h1 : S k x := by rw [hSm k x z hx]; exact hSz
            have h2 := par_mono F (σ := σ) (fun _ _ => False) H lam x hl.1
            have h3 : par F σ (fun _ _ => False) H lam k x = k := h1
            have h4 := par_le F (σ := σ) (fun _ _ => False) H lam l x
            have h5 := stop_par F (σ := σ) (fun _ _ => False) H lam l x
            simp only at h2
            by_contra hne
            exact hsel ⟨_, h4, by omega, by omega, h5⟩
          have hA := fun i' => avg_le_of_par F (fun _ _ => False) H lam hσ hlam1 hH l x i'
          rw [hpar] at hA
          have bound : ∀ q : X → ℝ, (∀ y, 0 ≤ q y) →
              avg F σ l (fun y => q y ^ t) x ≤ lam * avg F σ k (fun y => q y ^ t) x →
              pavg F σ t l q x ≤ lam * pavg F σ t k q z := by
            intro q hq h1
            have h2 : pavg F σ t k q z = pavg F σ t k q x := (pavg_meas F σ t k q x z hx).symm
            rw [h2]
            have h3 : 0 ≤ avg F σ k (fun y => q y ^ t) x :=
              avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hq y) t
            calc _ ≤ (lam * avg F σ k (fun y => q y ^ t) x) ^ (1 / t) :=
                  Real.rpow_le_rpow (avg_nonneg F hσ fun y _ => Real.rpow_nonneg (hq y) t) h1
                    (by positivity)
              _ = lam ^ (1 / t) * pavg F σ t k q x := Real.mul_rpow (by linarith) h3
              _ ≤ _ := by
                  refine mul_le_mul_of_nonneg_right ?_ (pavg_nonneg F hσ hq x)
                  calc lam ^ (1 / t) ≤ lam ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1
                        (by rw [div_le_one ht0]; exact ht)
                    _ = lam := Real.rpow_one lam
          have b1 : pavg F σ t l (fun y => ‖u ε i y‖) x ≤ 2 * (lam * a) := by
            refine (pavg_mono F hσ ht0 (fun _ => norm_nonneg _) fun y _ => hu y).trans ?_
            rw [pavg_smul F hσ ht0 zero_le_two (hΦ _ k)]
            exact mul_le_mul_of_nonneg_left (bound _ (hΦ _ k) (hA (Sum.inl (e i)))) zero_le_two
          have b2 : pavg F σ t l (fun y => ‖v ε i y‖) x ≤ 2 * (lam * b) := by
            refine (pavg_mono F hσ ht0 (fun _ => norm_nonneg _) fun y _ => hv y).trans ?_
            rw [pavg_smul F hσ ht0 zero_le_two (hΨ _ k)]
            exact mul_le_mul_of_nonneg_left (bound _ (hΨ _ k) (hA (Sum.inr (e i)))) zero_le_two
          calc _ ≤ 2 * (lam * a) * (2 * (lam * b)) := mul_le_mul b1 b2 hpv (by positivity)
            _ = _ := by ring
      have hpack := hS'.pack k hk (cellInd F k z) (cellInd_nonneg F k z) (cellInd_meas F k z)
      rw [sum_cellInd] at hpack
      refine hbd.trans ?_
      calc _ ≤ C * ∑ l ∈ Icc k N, ∑ x, 4 * lam ^ 2 * (a * b) *
            (σ x * (cellInd F k z x * ind S' l x)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl =>
              Finset.sum_le_sum fun x _ => ?_) hC
            by_cases hx : F.code k x = F.code k z
            · have h1 := mul_le_mul_of_nonneg_left (key l hl x hx) (mul_nonneg (hσ x).le
                (mul_nonneg (cellInd_nonneg F k z x) (ind_nonneg S' l x)))
              linarith
            · simp [cellInd, hx]
        _ = C * (4 * lam ^ 2 * (a * b) * ∑ l ∈ Icc k N, ∑ x,
            σ x * (cellInd F k z x * ind S' l x)) := by simp only [Finset.mul_sum]
        _ ≤ C * (4 * lam ^ 2 * (a * b) * (Λ * csum F k σ z)) := by gcongr
        _ = _ := by rw [hlam]; ring
    have hcrd0 : 0 < (Fintype.card (Fin (N + 1) × X → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have h1 : (Fintype.card (Fin (N + 1) × X → Bool) : ℝ) * ‖T k z‖ ≤
        (Fintype.card (Fin (N + 1) × X → Bool) : ℝ) * (csum F k σ z * (64 * (Fintype.card I : ℝ) ^ 2
          * C * Λ * ∑ i, pavg F σ t k (Φ (e i) k) z * pavg F σ t k (Ψ (e i) k) z)) := by
      calc _ = ‖crd * T k z‖ := by rw [norm_mul, hcrd, Complex.norm_natCast]
        _ ≤ ∑ ε : Fin (N + 1) × X → Bool, ∑ i, ‖form L (u ε i) (v ε i)‖ := by
            rw [average]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ => norm_sum_le _ _)
        _ ≤ ∑ _ε : Fin (N + 1) × X → Bool, ∑ i, csum F k σ z * (64 * (Fintype.card I : ℝ) ^ 2 *
              C * Λ * (pavg F σ t k (Φ (e i) k) z * pavg F σ t k (Ψ (e i) k) z)) :=
            Finset.sum_le_sum fun ε _ => Finset.sum_le_sum fun i _ => piece ε i
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp only [Finset.mul_sum]
    exact le_of_mul_le_mul_left h1 hcrd0
  -- summation over the selected cells
  have decomp : ∑ x, ∑ y, L x y * K x y = ∑ k ∈ range (N + 1), ∑ z,
      ((σ z / csum F k σ z * ind S k z : ℝ) : ℂ) * T k z := by
    have h1 : ∀ k x y, ∑ z, ((σ z / csum F k σ z * ind S k z : ℝ) : ℂ) *
        (if F.code k x = F.code k z ∧ F.code k y = F.code k z ∧ ¬ same k x y then
          L x y * K x y else 0) =
        (if F.code k x = F.code k y ∧ S k x ∧ ¬ same k x y then (1 : ℂ) else 0) *
          (L x y * K x y) := by
      intro k x y
      by_cases hxy : F.code k x = F.code k y
      swap
      · rw [ite_eq_right fun h => hxy h.1, zero_mul]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [ite_eq_right fun h => hxy (h.1.trans h.2.1.symm), mul_zero]
      by_cases hs : same k x y
      · simp [hs]
      have h2 : ∀ z, ((σ z / csum F k σ z * ind S k z : ℝ) : ℂ) *
          (if F.code k x = F.code k z ∧ F.code k y = F.code k z ∧ ¬ same k x y then
            L x y * K x y else 0) =
          (((if F.code k z = F.code k x then σ z else 0) * (ind S k x / csum F k σ x) : ℝ) : ℂ) *
            (L x y * K x y) := by
        intro z
        by_cases hz : F.code k x = F.code k z
        · rw [ite_eq_left ⟨hz, hxy.symm.trans hz, hs⟩, ite_eq_left hz.symm, csum_meas F k σ x z hz,
            ind_meas F hSm k x z hz]
          congr 2; ring
        · rw [ite_eq_right fun h => hz h.1, ite_eq_right fun h => hz h.symm]; simp
      simp only [h2]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_mul]
      change (((csum F k σ x) * (ind S k x / csum F k σ x) : ℝ) : ℂ) * _ = _
      rw [mul_div_cancel₀ _ (csum_pos F hσ k x).ne']
      by_cases hSx : S k x
      · rw [ite_eq_left ⟨hxy, hSx, hs⟩, show ind S k x = 1 from ite_eq_left hSx]; simp
      · rw [ite_eq_right fun h => hSx h.2.1, show ind S k x = 0 from ite_eq_right hSx]; simp
    calc _ = ∑ x, ∑ y, ∑ k ∈ range (N + 1),
          (if F.code k x = F.code k y ∧ S k x ∧ ¬ same k x y then (1 : ℂ) else 0) *
            (L x y * K x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, once, one_mul]
      _ = ∑ k ∈ range (N + 1), ∑ x, ∑ y,
          (if F.code k x = F.code k y ∧ S k x ∧ ¬ same k x y then (1 : ℂ) else 0) *
            (L x y * K x y) := by
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [← h1, T, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  rw [decomp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have hcs := csum_pos F hσ k z
  have hw : 0 ≤ σ z / csum F k σ z * ind S k z :=
    mul_nonneg (div_nonneg (hσ z).le hcs.le) (ind_nonneg S k z)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  by_cases hSz : S k z
  · refine (mul_le_mul_of_nonneg_left (local_bound k (by have := mem_range.1 hk; omega) z hSz)
      hw).trans (le_of_eq ?_)
    field_simp
  · have : ind S k z = 0 := ite_eq_right hSz
    simp [this]

end SparseMatrixBloom
