import SparseMatrixBloom.Maximal

/-!
# Stopping families, Carleson packing and sparseness

Families of cells are predicates `S k x` ("the cell of level `k` containing `x` is selected").
-/

open Finset

namespace SparseMatrixBloom

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}

open Classical in
/-- The indicator of a selected cell. -/
noncomputable def ind (S : ℕ → X → Prop) (k : ℕ) (x : X) : ℝ := if S k x then 1 else 0

omit [Fintype X] [DecidableEq X] in
theorem ind_nonneg (S : ℕ → X → Prop) (k : ℕ) (x : X) : 0 ≤ ind S k x := by
  unfold ind; split_ifs <;> norm_num

/-- A family of cells of `F` whose total measure inside every cell `Q` is at most `Λ` times the
measure of `Q`. -/
structure Carleson (σ : X → ℝ) (S : ℕ → X → Prop) (Λ : ℝ) : Prop where
  meas : ∀ k, Meas F k (S k)
  pack : ∀ i ≤ F.depth, ∀ h : X → ℝ, (∀ x, 0 ≤ h x) → Meas F i h →
    ∑ k ∈ Icc i F.depth, ∑ x, σ x * (h x * ind S k x) ≤ Λ * ∑ x, σ x * h x

omit [Fintype X] [DecidableEq X] in
theorem ind_meas {S : ℕ → X → Prop} (hS : ∀ k, Meas F k (S k)) (k : ℕ) : Meas F k (ind S k) :=
  fun x y h => by
    have e : S k x ↔ S k y := iff_of_eq (hS k x y h)
    unfold ind
    by_cases hx : S k x
    · rw [ite_eq_left hx, ite_eq_left (e.1 hx)]
    · rw [ite_eq_right hx, ite_eq_right fun hy => hx (e.2 hy)]

/-- **Carleson families are sparse** (with fractional disjoint parts). -/
theorem Carleson.sparse (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} {Λ : ℝ} (hΛ : 0 < Λ)
    (hS : Carleson F σ S Λ) :
    ∃ e : ℕ → X → ℝ, (∀ k x, 0 ≤ e k x) ∧ (∀ x, ∑ k ∈ range (F.depth + 1), e k x ≤ 1) ∧
      ∀ k ≤ F.depth, ∀ h : X → ℝ, Meas F k h →
        ∑ x, σ x * (h x * ind S k x) = Λ * ∑ x, σ x * (h x * e k x) := by
  set N := F.depth with hN
  have main : ∀ n ≤ N + 1, ∃ e : ℕ → X → ℝ, (∀ k x, 0 ≤ e k x) ∧
      (∀ x, ∑ k ∈ Ico (N + 1 - n) (N + 1), e k x ≤ 1) ∧
      ∀ k ∈ Ico (N + 1 - n) (N + 1), ∀ h : X → ℝ, Meas F k h →
        ∑ x, σ x * (h x * ind S k x) = Λ * ∑ x, σ x * (h x * e k x) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨e, e0, e1, e2⟩ := ih (by omega)
      set k := N + 1 - (n + 1) with hk
      have hkn : N + 1 - n = k + 1 := by omega
      rw [hkn] at e1 e2
      have hkN : k ≤ N := by omega
      set R : X → ℝ := fun x => 1 - ∑ l ∈ Ico (k + 1) (N + 1), e l x with hR
      have hR0 : ∀ x, 0 ≤ R x := fun x => sub_nonneg.2 (e1 x)
      -- enough room is left in every selected cell
      have room : ∀ z, 1 / Λ * ind S k z ≤ avg F σ k R z := by
        intro z
        have hm : Meas F k fun x => 1 / Λ * ind S k x := fun x y hxy => by
          simp only [ind_meas F hS.meas k x y hxy]
        rw [← avg_of_meas F hσ hm z]
        refine avg_le_of_sum F hσ (fun h h0 hh => ?_) z
        have hp := hS.pack k hkN h h0 hh
        have hsplit : Icc k N = insert k (Ico (k + 1) (N + 1)) := by
          ext l; simp only [mem_Icc, mem_insert, mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)] at hp
        have h3 : ∑ l ∈ Ico (k + 1) (N + 1), ∑ x, σ x * (h x * ind S l x) =
            Λ * ∑ x, σ x * (h x * ∑ l ∈ Ico (k + 1) (N + 1), e l x) := by
          rw [Finset.sum_congr rfl fun l hl => e2 l hl h
            (hh.mono F (by have := (mem_Ico.1 hl).1; omega)), ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by simp only [Finset.mul_sum]
        have h4 : ∑ x, σ x * (h x * R x) = ∑ x, σ x * h x -
            ∑ x, σ x * (h x * ∑ l ∈ Ico (k + 1) (N + 1), e l x) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by
            simp only [hR]; ring
        have h5 : ∑ x, σ x * (h x * (1 / Λ * ind S k x)) =
            1 / Λ * ∑ x, σ x * (h x * ind S k x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h5, h4, one_div, inv_mul_le_iff₀ hΛ, mul_sub]
        rw [h3] at hp
        linarith
      set g : X → ℝ := fun x => ind S k x / (Λ * avg F σ k R x) with hg
      have hgm : Meas F k g := fun x y hxy => by
        simp only [hg, ind_meas F hS.meas k x y hxy, avg_meas F σ k R x y hxy]
      have hav : ∀ x, 0 ≤ avg F σ k R x := fun x => avg_nonneg F hσ fun y _ => hR0 y
      have hg0 : ∀ x, 0 ≤ g x := fun x =>
        div_nonneg (ind_nonneg S k x) (mul_nonneg hΛ.le (hav x))
      have hg1 : ∀ x, g x ≤ 1 := fun x => by
        have h6 := room x
        refine div_le_one_of_le₀ ?_ (mul_nonneg hΛ.le (hav x))
        rwa [one_div, inv_mul_le_iff₀ hΛ] at h6
      refine ⟨Function.update e k fun x => g x * R x, ?_, ?_, ?_⟩
      · intro l x
        by_cases hl : l = k
        · subst hl; simpa using mul_nonneg (hg0 x) (hR0 x)
        · rw [Function.update_of_ne hl]; exact e0 l x
      · intro x
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Function.update_self,
          Finset.sum_congr rfl fun l hl => by
            rw [Function.update_of_ne (by have := (mem_Ico.1 hl).1; omega)]]
        have := mul_le_of_le_one_left (hR0 x) (hg1 x)
        have h7 : R x + ∑ l ∈ Ico (k + 1) (N + 1), e l x = 1 := by simp only [hR]; ring
        linarith
      · intro l hl h hh
        by_cases hlk : l = k
        · subst hlk
          rw [Function.update_self]
          have hm : Meas F k fun x => h x * g x := fun x y hxy => by
            simp only [hh x y hxy, hgm x y hxy]
          have h8 := sum_avg F hσ hm R
          rw [Finset.sum_congr rfl fun x _ => show σ x * (h x * (g x * R x)) =
            σ x * (h x * g x * R x) by ring, ← h8, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hi : ind S k x = 0
          · simp [hg, hi]
          · have h9 : 0 < avg F σ k R x := by
              have h10 := room x
              have : 0 < ind S k x := lt_of_le_of_ne (ind_nonneg S k x) (Ne.symm hi)
              exact lt_of_lt_of_le (by positivity) h10
            simp only [hg]; field_simp
        · rw [Function.update_of_ne hlk]
          exact e2 l (by simp only [mem_Ico] at hl ⊢; omega) h hh
  obtain ⟨e, h0, h1, h2⟩ := main (N + 1) le_rfl
  rw [Nat.sub_self] at h1 h2
  refine ⟨e, h0, fun x => by rw [Finset.range_eq_Ico]; exact h1 x, fun k hk h hh => ?_⟩
  exact h2 k (by simp only [mem_Ico]; omega) h hh

/-- **Carleson embedding** for functions constant on cells. -/
theorem Carleson.embed (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} {Λ : ℝ} (hΛ : 0 < Λ)
    (hS : Carleson F σ S Λ) {a : ℕ → X → ℝ} (ha : ∀ k, Meas F k (a k)) {A : X → ℝ}
    (hA0 : ∀ x, 0 ≤ A x) (hA : ∀ k ≤ F.depth, ∀ x, a k x ≤ A x) :
    ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x * a k x) ≤ Λ * ∑ x, σ x * A x := by
  obtain ⟨e, e0, e1, e2⟩ := hS.sparse F hσ hΛ
  calc _ = ∑ k ∈ range (F.depth + 1), Λ * ∑ x, σ x * (a k x * e k x) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← e2 k (by have := mem_range.1 hk; omega) _ (ha k)]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = Λ * ∑ x, σ x * ∑ k ∈ range (F.depth + 1), a k x * e k x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ ≤ Λ * ∑ x, σ x * A x := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left ?_ (hσ x).le) hΛ.le
        calc _ ≤ ∑ k ∈ range (F.depth + 1), A x * e k x := Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_right (hA k (by have := mem_range.1 hk; omega) x) (e0 k x)
          _ = A x * ∑ k ∈ range (F.depth + 1), e k x := by rw [Finset.mul_sum]
          _ ≤ A x := mul_le_of_le_one_right (hA0 x) (e1 x)

section stopping

variable {I : Type*} [Fintype I]

/-- The level of the last selected cell containing `x`, up to level `k`.  A cell is selected when
it belongs to the given family `S₀`, or when one of the averages of `H i j`, where `j` is the level
of the last selected cell, has increased by the factor `lam`. -/
noncomputable def par (σ : X → ℝ) (S₀ : ℕ → X → Prop) (H : I → ℕ → X → ℝ) (lam : ℝ) :
    ℕ → X → ℕ
  | 0, _ => 0
  | k + 1, x =>
    open Classical in
    if S₀ (k + 1) x ∨ ∃ i, lam * avg F σ (par σ S₀ H lam k x) (H i (par σ S₀ H lam k x)) x <
        avg F σ (k + 1) (H i (par σ S₀ H lam k x)) x
    then k + 1 else par σ S₀ H lam k x

variable (S₀ : ℕ → X → Prop) (H : I → ℕ → X → ℝ) (lam : ℝ)

/-- The stopping family. -/
def Stop (σ : X → ℝ) (S₀ : ℕ → X → Prop) (H : I → ℕ → X → ℝ) (lam : ℝ) (k : ℕ) (x : X) : Prop :=
  par F σ S₀ H lam k x = k

/-- The condition under which the cell of level `k + 1` containing `x` is selected. -/
def Sel (σ : X → ℝ) (S₀ : ℕ → X → Prop) (H : I → ℕ → X → ℝ) (lam : ℝ) (k : ℕ) (x : X) : Prop :=
  S₀ (k + 1) x ∨ ∃ i, lam * avg F σ (par F σ S₀ H lam k x) (H i (par F σ S₀ H lam k x)) x <
    avg F σ (k + 1) (H i (par F σ S₀ H lam k x)) x

theorem par_of_sel {k : ℕ} {x : X} (h : Sel F σ S₀ H lam k x) :
    par F σ S₀ H lam (k + 1) x = k + 1 := ite_eq_left h

theorem par_of_not_sel {k : ℕ} {x : X} (h : ¬ Sel F σ S₀ H lam k x) :
    par F σ S₀ H lam (k + 1) x = par F σ S₀ H lam k x := ite_eq_right h

theorem par_le (k : ℕ) (x : X) : par F σ S₀ H lam k x ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases h : Sel F σ S₀ H lam k x
    · rw [par_of_sel F S₀ H lam h]
    · rw [par_of_not_sel F S₀ H lam h]; omega

theorem par_succ_of_not (k : ℕ) (x : X) (h : ¬ Stop F σ S₀ H lam (k + 1) x) :
    par F σ S₀ H lam (k + 1) x = par F σ S₀ H lam k x :=
  par_of_not_sel F S₀ H lam fun hc => h (par_of_sel F S₀ H lam hc)

theorem par_mono (x : X) : Monotone fun k => par F σ S₀ H lam k x :=
  monotone_nat_of_le_succ fun k => by
    by_cases h : Stop F σ S₀ H lam (k + 1) x
    · have h1 := par_le F (σ := σ) S₀ H lam k x
      have h2 : par F σ S₀ H lam (k + 1) x = k + 1 := h
      change par F σ S₀ H lam k x ≤ par F σ S₀ H lam (k + 1) x
      omega
    · exact (par_succ_of_not F S₀ H lam k x h).ge

theorem stop_par (k : ℕ) (x : X) : Stop F σ S₀ H lam (par F σ S₀ H lam k x) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : Stop F σ S₀ H lam (k + 1) x
    · have h2 : par F σ S₀ H lam (k + 1) x = k + 1 := h
      rw [h2]; exact h
    · rw [par_succ_of_not F S₀ H lam k x h]; exact ih

theorem par_meas (hS₀ : ∀ k, Meas F k (S₀ k)) (k : ℕ) : Meas F k (par F σ S₀ H lam k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro x y h
    have h1 := ih x y (F.nested k x y h)
    have hle := par_le F (σ := σ) S₀ H lam k x
    have h2 : ∀ i, avg F σ (par F σ S₀ H lam k x) (H i (par F σ S₀ H lam k x)) x =
        avg F σ (par F σ S₀ H lam k x) (H i (par F σ S₀ H lam k x)) y := fun i =>
      avg_meas F σ _ _ x y (nested_le F (by omega) h)
    have h3 : ∀ i, avg F σ (k + 1) (H i (par F σ S₀ H lam k x)) x =
        avg F σ (k + 1) (H i (par F σ S₀ H lam k x)) y := fun i => avg_meas F σ _ _ x y h
    have e : Sel F σ S₀ H lam k x ↔ Sel F σ S₀ H lam k y := by
      unfold Sel
      rw [← h1]
      exact or_congr (iff_of_eq (hS₀ (k + 1) x y h)) (exists_congr fun i => by rw [h2 i, h3 i])
    by_cases hx : Sel F σ S₀ H lam k x
    · rw [par_of_sel F S₀ H lam hx, par_of_sel F S₀ H lam (e.1 hx)]
    · rw [par_of_not_sel F S₀ H lam hx, par_of_not_sel F S₀ H lam fun hy => hx (e.2 hy), h1]

theorem stop_meas (hS₀ : ∀ k, Meas F k (S₀ k)) (k : ℕ) : Meas F k (Stop F σ S₀ H lam k) :=
  fun x y h => by simp only [Stop, par_meas F S₀ H lam hS₀ k x y h]

/-- Between two selections the averages are controlled. -/
theorem avg_le_of_par (hσ : ∀ x, 0 < σ x) (hlam : 1 ≤ lam) (hH : ∀ i j x, 0 ≤ H i j x)
    (k : ℕ) (x : X) (i : I) :
    avg F σ k (H i (par F σ S₀ H lam k x)) x ≤
      lam * avg F σ (par F σ S₀ H lam k x) (H i (par F σ S₀ H lam k x)) x := by
  by_cases h : Stop F σ S₀ H lam k x
  · have h2 : par F σ S₀ H lam k x = k := h
    rw [h2]
    exact le_mul_of_one_le_left (avg_nonneg F hσ fun y _ => hH i k y) hlam
  · cases k with
    | zero => exact absurd rfl h
    | succ k =>
      rw [par_succ_of_not F S₀ H lam k x h]
      have hc : ¬ Sel F σ S₀ H lam k x := fun hc => h (par_of_sel F S₀ H lam hc)
      exact not_lt.1 fun hlt => hc (Or.inr ⟨i, hlt⟩)

theorem mem_of_initial {k : ℕ} {x : X} (h : S₀ (k + 1) x) : Stop F σ S₀ H lam (k + 1) x := by
  exact par_of_sel F S₀ H lam (Or.inl h)

/-- **Packing of stopping families.**  If the factor `lam` is at least twice the number of stopping
functions, and `S₀` satisfies the Carleson condition with constant `Λ₀`, then the stopping family
satisfies it with constant `2 (1 + Λ₀)`. -/
theorem stop_carleson (hσ : ∀ x, 0 < σ x) (hlam : 2 * (Fintype.card I : ℝ) ≤ lam)
    (hlam0 : 0 < lam) (hH : ∀ i j x, 0 ≤ H i j x) {Λ₀ : ℝ} (hΛ₀ : Carleson F σ S₀ Λ₀) :
    Carleson F σ (Stop F σ S₀ H lam) (2 * (1 + Λ₀)) := by
  classical
  refine ⟨stop_meas F S₀ H lam hΛ₀.meas, fun i hi h h0 hh => ?_⟩
  set P := par F σ S₀ H lam with hP
  set S := Stop F σ S₀ H lam with hSdef
  set N := F.depth with hN
  have hPm := par_meas F (σ := σ) S₀ H lam hΛ₀.meas
  have hSm : ∀ k, Meas F k (ind S k) := ind_meas F (stop_meas F S₀ H lam hΛ₀.meas)
  have hσh : ∀ x, 0 ≤ σ x * h x := fun x => mul_nonneg (hσ x).le (h0 x)
  -- the events "the first selection after `j` occurs at `k`"
  let T : ℕ → ℕ → X → Prop := fun j k x => S k x ∧ P (k - 1) x = j
  let U : ℕ → X → Prop := fun k x => S k x ∧ (k = i ∨ P (k - 1) x < i)
  have hU : ∀ x, ∑ k ∈ Icc i N, (if U k x then (1 : ℝ) else 0) ≤ 1 := by
    intro x
    rw [Finset.sum_boole]
    have : #{k ∈ Icc i N | U k x} ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_Icc] at ha hb
      have key : ∀ a b, i ≤ a → a < b → S a x → (b = i ∨ P (b - 1) x < i) → False := by
        intro a b hia hab hSa hb
        have h1 : P a x = a := hSa
        have h2 := par_mono F (σ := σ) S₀ H lam x (show a ≤ b - 1 by omega)
        change P a x ≤ P (b - 1) x at h2
        rcases hb with h3 | h3 <;> omega
      rcases lt_trichotomy a b with hab | hab | hab
      · exact (key a b ha.1.1 hab ha.2.1 hb.2.2).elim
      · exact hab
      · exact (key b a hb.1.1 hab hb.2.1 ha.2.2).elim
    exact_mod_cast this
  have hT : ∀ j x, ∑ k ∈ Ioc j N, (if T j k x then (1 : ℝ) else 0) ≤ ind S j x := by
    intro j x
    by_cases hj : S j x
    · have e : ind S j x = 1 := ite_eq_left hj
      rw [e, Finset.sum_boole]
      have : #{k ∈ Ioc j N | T j k x} ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [mem_filter, mem_Ioc] at ha hb
        have key : ∀ a b, j < a → a < b → S a x → P (b - 1) x = j → False := by
          intro a b hja hab hSa h3
          have h1 : P a x = a := hSa
          have h2 := par_mono F (σ := σ) S₀ H lam x (show a ≤ b - 1 by omega)
          change P a x ≤ P (b - 1) x at h2
          omega
        rcases lt_trichotomy a b with hab | hab | hab
        · exact (key a b ha.1.1 hab ha.2.1 hb.2.2).elim
        · exact hab
        · exact (key b a hb.1.1 hab hb.2.1 ha.2.2).elim
      exact_mod_cast this
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hj ?_))
        (ind_nonneg S j x)
      have h3 : P (k - 1) x = j := hk.2
      have := stop_par F (σ := σ) S₀ H lam (k - 1) x
      change S (P (k - 1) x) x at this
      rwa [h3] at this
  -- classification of the selected cells
  have hclass : ∀ k ∈ Icc i N, ∀ x, ind S k x ≤ (if U k x then (1 : ℝ) else 0) + ind S₀ k x +
      ∑ j ∈ Icc i N, if j < k then ∑ l, (if T j k x ∧ lam * avg F σ j (H l j) x <
        avg F σ k (H l j) x then (1 : ℝ) else 0) else 0 := by
    intro k hk x
    rw [mem_Icc] at hk
    have hs0 : 0 ≤ ∑ j ∈ Icc i N, if j < k then ∑ l, (if T j k x ∧ lam * avg F σ j (H l j) x <
        avg F σ k (H l j) x then (1 : ℝ) else 0) else 0 :=
      Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
        · exact le_rfl
    have hu0 : (0 : ℝ) ≤ if U k x then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    by_cases hS : S k x
    swap
    · have : ind S k x = 0 := ite_eq_right hS
      rw [this]; linarith [ind_nonneg S₀ k x]
    have e1 : ind S k x = 1 := ite_eq_left hS
    rw [e1]
    by_cases hUk : U k x
    · rw [ite_eq_left hUk]; linarith [ind_nonneg S₀ k x]
    by_cases hS₀k : S₀ k x
    · have : ind S₀ k x = 1 := ite_eq_left hS₀k
      linarith
    have hki : k ≠ i ∧ i ≤ P (k - 1) x := by
      constructor
      · rintro rfl; exact hUk ⟨hS, Or.inl rfl⟩
      · by_contra hlt; exact hUk ⟨hS, Or.inr (by omega)⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hle := par_le F (σ := σ) S₀ H lam k' x
    change P k' x ≤ k' at hle
    rw [Nat.add_sub_cancel] at hki
    have hosc : ∃ l, lam * avg F σ (P k' x) (H l (P k' x)) x <
        avg F σ (k' + 1) (H l (P k' x)) x := by
      by_cases hc : Sel F σ S₀ H lam k' x
      · exact hc.resolve_left hS₀k
      · have h1 : P k' x = k' + 1 := (par_of_not_sel F S₀ H lam hc).symm.trans hS
        omega
    obtain ⟨l, hl⟩ := hosc
    have hsingle : (1 : ℝ) ≤ ∑ j ∈ Icc i N, if j < k' + 1 then ∑ l, (if T j (k' + 1) x ∧
        lam * avg F σ j (H l j) x < avg F σ (k' + 1) (H l j) x then (1 : ℝ) else 0) else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => if j < k' + 1 then
        ∑ l, (if T j (k' + 1) x ∧ lam * avg F σ j (H l j) x < avg F σ (k' + 1) (H l j) x
          then (1 : ℝ) else 0) else 0) (fun j _ => ?_)
          (mem_Icc.2 ⟨hki.2, by omega⟩ : P k' x ∈ Icc i N))
      · simp only [ite_eq_left (show P k' x < k' + 1 by omega)]
        refine le_trans ?_ (Finset.single_le_sum (f := fun l => if T (P k' x) (k' + 1) x ∧
          lam * avg F σ (P k' x) (H l (P k' x)) x < avg F σ (k' + 1) (H l (P k' x)) x
            then (1 : ℝ) else 0) (fun l _ => by split_ifs <;> norm_num) (Finset.mem_univ l))
        rw [ite_eq_left ⟨⟨hS, by simp⟩, hl⟩]
      · split_ifs
        · exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
        · exact le_rfl
    linarith [ind_nonneg S₀ (k' + 1) x]
  -- the weak type estimate for one parent level and one stopping function
  have hweak : ∀ j ∈ Icc i N, ∀ l, ∑ k ∈ Ioc j N, ∑ x, σ x * (h x * (if T j k x ∧
      lam * avg F σ j (H l j) x < avg F σ k (H l j) x then (1 : ℝ) else 0)) ≤
      1 / lam * ∑ x, σ x * (h x * ind S j x) := by
    intro j hj l
    set a := avg F σ j (H l j) with ha
    have ha0 : ∀ x, 0 ≤ a x := fun x => avg_nonneg F hσ fun y _ => hH l j y
    have ham : Meas F j a := avg_meas F σ j (H l j)
    have h1 : ∀ k ∈ Ioc j N, ∑ x, σ x * (h x * (if T j k x ∧
        lam * a x < avg F σ k (H l j) x then (1 : ℝ) else 0)) ≤
        ∑ x, σ x * (h x * ((if T j k x then 1 else 0) / (lam * a x)) * H l j x) := by
      intro k hk
      rw [mem_Ioc] at hk
      have hm : Meas F k fun x => h x * ((if T j k x then 1 else 0) / (lam * a x)) := by
        intro x y hxy
        have t : T j k x ↔ T j k y := by
          simp only [T]
          rw [show S k x = S k y from stop_meas F S₀ H lam hΛ₀.meas k x y hxy,
            show P (k - 1) x = P (k - 1) y from hPm (k - 1) x y (nested_le F (by omega) hxy)]
        simp only [t, hh x y (nested_le F (by rw [mem_Icc] at hj; omega) hxy),
          ham x y (nested_le F (by omega) hxy)]
      rw [← sum_avg F hσ hm (H l j)]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hσ x).le
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      have hk0 : 0 ≤ avg F σ k (H l j) x := avg_nonneg F hσ fun y _ => hH l j y
      by_cases hTx : T j k x
      · rw [ite_eq_left hTx]
        by_cases hc : lam * a x < avg F σ k (H l j) x
        · rw [ite_eq_left ⟨hTx, hc⟩]
          have hapos : 0 < a x := by
            refine lt_of_le_of_ne (ha0 x) fun hz => ?_
            -- if the average over the parent vanishes then so does the one over the child
            have hzero : ∀ y, F.code j y = F.code j x → H l j y = 0 := by
              intro y hy
              by_contra hne
              have := avg_pos F hσ (hH l j) hy (lt_of_le_of_ne (hH l j y) (Ne.symm hne))
              exact absurd hz this.ne
            have : avg F σ k (H l j) x = 0 := by
              rw [avg_congr F (g := fun _ => 0)
                fun y hy => hzero y (nested_le F (by omega) hy), avg_const F hσ]
            rw [this, ← hz, mul_zero] at hc
            exact lt_irrefl _ hc
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        · rw [ite_eq_right fun h' => hc h'.2]
          exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hlam0.le (ha0 x))) hk0
      · rw [ite_eq_right hTx, ite_eq_right fun h' => hTx h'.1]; simp
    refine (Finset.sum_le_sum h1).trans ?_
    have hm2 : Meas F j fun x => h x * (ind S j x / (lam * a x)) := fun x y hxy => by
      rw [mem_Icc] at hj
      simp only [hh x y (nested_le F hj.1 hxy), ham x y hxy,
        hSm j x y hxy]
    calc _ = ∑ x, σ x * (h x * ((∑ k ∈ Ioc j N, if T j k x then (1 : ℝ) else 0) /
          (lam * a x)) * H l j x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ x, σ x * (h x * (ind S j x / (lam * a x)) * H l j x) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (h0 x)) (hH l j x)) (hσ x).le
          exact div_le_div_of_nonneg_right (hT j x) (mul_nonneg hlam0.le (ha0 x))
      _ = ∑ x, σ x * (h x * (ind S j x / (lam * a x)) * a x) := (sum_avg F hσ hm2 (H l j)).symm
      _ ≤ _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rcases (ha0 x).eq_or_lt with hz | hz
          · rw [← hz, mul_zero, mul_zero]
            exact mul_nonneg (by positivity) (mul_nonneg (hσ x).le
              (mul_nonneg (h0 x) (ind_nonneg S j x)))
          · refine le_of_eq ?_; field_simp
  set A := ∑ k ∈ Icc i N, ∑ x, σ x * (h x * ind S k x) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hσ x).le (mul_nonneg (h0 x) (ind_nonneg S k x))
  have b1 : ∑ k ∈ Icc i N, ∑ x, σ x * (h x * (if U k x then (1 : ℝ) else 0)) ≤
      ∑ x, σ x * h x := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    exact mul_le_of_le_one_right (hσh x) (hU x)
  have b2 := hΛ₀.pack i hi h h0 hh
  have b3 : ∑ k ∈ Icc i N, ∑ x, σ x * (h x * ∑ j ∈ Icc i N, if j < k then ∑ l, (if T j k x ∧
      lam * avg F σ j (H l j) x < avg F σ k (H l j) x then (1 : ℝ) else 0) else 0) ≤
      1 / 2 * A := by
    have e1 : ∑ k ∈ Icc i N, ∑ x, σ x * (h x * ∑ j ∈ Icc i N, if j < k then ∑ l, (if T j k x ∧
        lam * avg F σ j (H l j) x < avg F σ k (H l j) x then (1 : ℝ) else 0) else 0) =
        ∑ j ∈ Icc i N, ∑ l, ∑ k ∈ Ioc j N, ∑ x, σ x * (h x * (if T j k x ∧
          lam * avg F σ j (H l j) x < avg F σ k (H l j) x then (1 : ℝ) else 0)) := by
      calc _ = ∑ k ∈ Icc i N, ∑ j ∈ Icc i N, if j < k then ∑ l, ∑ x, σ x * (h x * (if T j k x ∧
            lam * avg F σ j (H l j) x < avg F σ k (H l j) x then (1 : ℝ) else 0)) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
            · simp
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [mem_Icc] at hj
            rw [← Finset.sum_filter, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr ?_ fun _ _ => rfl
            ext k; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    rw [e1]
    calc _ ≤ ∑ j ∈ Icc i N, ∑ _l : I, 1 / lam * ∑ x, σ x * (h x * ind S j x) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l _ => hweak j hj l
      _ = (Fintype.card I : ℝ) / lam * A := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [hA, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 1 / 2 * A := by
          refine mul_le_mul_of_nonneg_right ?_ hA0
          rw [div_le_div_iff₀ hlam0 two_pos]; linarith
  have total : A ≤ ∑ x, σ x * h x + Λ₀ * ∑ x, σ x * h x + 1 / 2 * A := by
    refine le_trans ?_ (add_le_add (add_le_add b1 b2) b3)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (hclass k hk x) (hσh x)
    linarith
  linarith

/-- The empty family. -/
theorem carleson_empty (σ : X → ℝ) : Carleson F σ (fun _ _ => False) 0 :=
  ⟨fun _ _ _ _ => rfl, fun i _ h _ _ => by simp [ind]⟩

/-- The family of all cells of one level. -/
theorem carleson_level (hσ : ∀ x, 0 < σ x) (j : ℕ) : Carleson F σ (fun k _ => k = j) 1 := by
  refine ⟨fun _ _ _ _ => rfl, fun i _ h h0 _ => ?_⟩
  rw [Finset.sum_comm, one_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
  refine mul_le_of_le_one_right (mul_nonneg (hσ x).le (h0 x)) ?_
  have h1 : ∀ k, k ≠ j → ind (fun k _ => k = j) k x = 0 := fun k hk => ite_eq_right hk
  by_cases hj : j ∈ Icc i F.depth
  · rw [Finset.sum_eq_single j (fun k _ hk => h1 k hk) (fun h => absurd hj h)]
    exact (ite_eq_left rfl).le
  · rw [Finset.sum_eq_zero fun k hk => h1 k fun e => hj (by rw [← e]; exact hk)]
    exact zero_le_one

end stopping

end SparseMatrixBloom
