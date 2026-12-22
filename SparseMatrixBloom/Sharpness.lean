import SparseMatrixBloom.Equivalence
import SparseMatrixBloom.Commutators

/-!
# Sharpness of the exponent for iterated commutators

A sequence of nested cells of measures `1, 1/2, …, 2^(-N)` for which the commutator of order `m`
grows as the power `m + 1` of the `A₂` constant.
-/

open Finset

namespace SparseMatrixBloom

/-- The points `0, …, N` with the nested cells `{k, …, N}`. -/
def tails (N : ℕ) : Filt (Fin (N + 1)) where
  code k x := ⟨min k x, by have := x.2; omega⟩
  depth := N
  nested k x y h := by simp only [Fin.mk.injEq] at h ⊢; omega
  sep x y h := by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by have := x.2; have := y.2; omega)
  top x y := by simp

/-- The masses of the points. -/
noncomputable def tmass (N n : ℕ) : ℝ := if n < N then (1 / 2) ^ (n + 1) else (1 / 2) ^ N

theorem tmass_pos (N n : ℕ) : 0 < tmass N n := by unfold tmass; split_ifs <;> positivity

theorem tcode {N k : ℕ} {x y : Fin (N + 1)} :
    (tails N).code k y = (tails N).code k x ↔ min k (y : ℕ) = min k x := by
  simp [tails]

theorem tmass_sum (N k : ℕ) (hk : k ≤ N) :
    ∑ y : Fin (N + 1), (if k ≤ (y : ℕ) then tmass N y else 0) = (1 / 2) ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if k ≤ n then tmass N n else 0) (N + 1),
    ← Finset.sum_filter]
  have e : (range (N + 1)).filter (fun n => k ≤ n) = Ico k (N + 1) := by
    ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e]
  induction hk using Nat.decreasingInduction with
  | self => simp [tmass]
  | of_succ k hk ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ih (by
      ext n; simp only [mem_filter, mem_range, mem_Ico]; omega)]
    unfold tmass; rw [ite_eq_left (by omega), pow_succ]; ring

theorem tmoment_sum (N k : ℕ) (hk : k ≤ N) :
    ∑ y : Fin (N + 1), (if k ≤ (y : ℕ) then tmass N y * ((y : ℕ) - k : ℝ) else 0) ≤
      (1 / 2) ^ k := by
  induction hk using Nat.decreasingInduction with
  | self =>
    refine (Finset.sum_nonpos fun y _ => ?_).trans (by positivity)
    split_ifs with h
    · have : (y : ℕ) = N := by have := y.2; omega
      rw [this]; simp
    · exact le_rfl
  | of_succ k hk ih =>
    have h1 := tmass_sum N (k + 1) (by omega)
    have h2 : ∑ y : Fin (N + 1), (if k ≤ (y : ℕ) then tmass N y * ((y : ℕ) - k : ℝ) else 0) =
        ∑ y : Fin (N + 1), (if k + 1 ≤ (y : ℕ) then tmass N y * ((y : ℕ) - (k + 1 : ℕ) : ℝ) else 0) +
          ∑ y : Fin (N + 1), (if k + 1 ≤ (y : ℕ) then tmass N y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : k + 1 ≤ (y : ℕ)
      · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_left h]; push_cast; ring
      · rw [ite_eq_right h, ite_eq_right h]
        split_ifs with h'
        · have : (y : ℕ) = k := by omega
          rw [this]; ring
        · ring
    rw [h2, h1]
    have : ((1 : ℝ) / 2) ^ k = (1 / 2) ^ (k + 1) + (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
    linarith

/-- Sums over the cell of level `k` at a point beyond `k`. -/
theorem tcsum_tail {N k : ℕ} {x : Fin (N + 1)} (hx : k ≤ (x : ℕ)) (g : Fin (N + 1) → ℝ) :
    csum (tails N) k g x = ∑ y : Fin (N + 1), if k ≤ (y : ℕ) then g y else 0 := by
  unfold csum
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (tails N).code k y = (tails N).code k x ↔ k ≤ (y : ℕ) := by rw [tcode]; omega
  simp only [this]

/-- Sums over the cell of level `k` at a point before `k`. -/
theorem tcsum_point {N k : ℕ} {x : Fin (N + 1)} (hx : (x : ℕ) < k) (g : Fin (N + 1) → ℝ) :
    csum (tails N) k g x = g x := by
  unfold csum
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left rfl]
  · intro y _ hy
    refine ite_eq_right fun h => hy (Fin.ext ?_)
    rw [tcode] at h; omega
  · intro h; exact absurd (Finset.mem_univ x) h

/-- The kernel of the sparse form over the cells `{k, …, N}`. -/
noncomputable def tkernel (N : ℕ) (x y : Fin (N + 1)) : ℝ :=
  tmass N x * tmass N y *
    ∑ k ∈ range (N + 1), if k ≤ (x : ℕ) ∧ k ≤ (y : ℕ) then (2 : ℝ) ^ k else 0

theorem geom_tail (i n : ℕ) (h : i ≤ n) :
    ∑ k ∈ Ico i n, ((1 : ℝ) / 2) ^ k = 2 * (1 / 2) ^ i - 2 * (1 / 2) ^ n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih, pow_succ]; ring

theorem geom_two (n : ℕ) : ∑ k ∈ range n, (2 : ℝ) ^ k ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

theorem tcarleson (N : ℕ) : Carleson (tails N) (fun x => tmass N x)
    (fun k x => k ≤ (x : ℕ)) 2 := by
  refine ⟨fun k x y h => ?_, fun i hi h h0 hh => ?_⟩
  · rw [tcode] at h; exact propext (by omega)
  have hi' : i ≤ N := hi
  set p : Fin (N + 1) := ⟨i, by omega⟩ with hp
  have hconst : ∀ x : Fin (N + 1), i ≤ (x : ℕ) → h x = h p := fun x hx =>
    hh x p (tcode.2 (by simp only [hp]; omega))
  have h1 : ∀ k ∈ Icc i (tails N).depth, ∑ x : Fin (N + 1),
      tmass N x * (h x * ind (fun k (x : Fin (N + 1)) => k ≤ (x : ℕ)) k x) = h p * (1 / 2) ^ k := by
    intro k hk
    rw [mem_Icc] at hk
    rw [← tmass_sum N k hk.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : k ≤ (x : ℕ)
    · rw [ite_eq_left hx, hconst x (by omega)]; simp only [ind, ite_eq_left hx]; ring
    · rw [ite_eq_right hx]; simp only [ind, ite_eq_right hx]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have e : Icc i (tails N).depth = Ico i (N + 1) := by
    ext k; simp only [mem_Icc, mem_Ico, tails]; omega
  rw [e, geom_tail i (N + 1) (by omega)]
  have h2 : h p * (1 / 2) ^ i ≤ ∑ x : Fin (N + 1), tmass N x * h x := by
    rw [← tmass_sum N i hi', Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · rw [hconst x hx, mul_comm]
    · rw [mul_zero]; exact mul_nonneg (tmass_pos N x).le (h0 x)
  have h3 : 0 ≤ h p * (1 / 2) ^ (N + 1) := mul_nonneg (h0 p) (by positivity)
  calc _ = 2 * (h p * (1 / 2) ^ i) - 2 * (h p * (1 / 2) ^ (N + 1)) := by ring
    _ ≤ _ := by linarith

theorem tcarleson' (N j : ℕ) : Carleson (tails N) (fun x => tmass N x)
    (fun k x => k ≤ (x : ℕ) ∨ k = j) 3 := by
  have h1 := tcarleson N
  have h2 := carleson_level (tails N) (σ := fun x => tmass N x) (fun x => tmass_pos N x) j
  refine ⟨fun k x y h => ?_, fun i hi h h0 hh => ?_⟩
  · have := h1.meas k x y h
    simp only at this ⊢; rw [this]
  have h3 := add_le_add (h1.pack i hi h h0 hh) (h2.pack i hi h h0 hh)
  rw [← add_mul, ← Finset.sum_add_distrib] at h3
  norm_num at h3
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) h3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (h0 x)) (tmass_pos N x).le
  simp only [ind]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem tlocalSparse (N : ℕ) : LocalSparse (tails N) (fun x => tmass N x)
    (fun x y => ((tkernel N x y : ℝ) : ℂ)) 1 2 3 := by
  intro j hj z f g hf hg
  have hj' : j ≤ N := hj
  refine ⟨_, tcarleson' N j, ?_⟩
  set S : ℕ → Fin (N + 1) → Prop := fun k x => k ≤ (x : ℕ) ∨ k = j with hS
  simp only [pavg_one]
  set Φ : (Fin (N + 1) → ℂ) → ℕ → ℝ :=
    fun q k => ∑ x : Fin (N + 1), if k ≤ (x : ℕ) then tmass N x * ‖q x‖ else 0 with hΦ
  have hΦ0 : ∀ q k, 0 ≤ Φ q k := fun q k => Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg (tmass_pos N x).le (norm_nonneg _)
    · exact le_rfl
  have hform : ‖form (fun x y => ((tkernel N x y : ℝ) : ℂ)) f g‖ ≤
      ∑ k ∈ range (N + 1), 2 ^ k * (Φ f k * Φ g k) := by
    unfold form
    calc _ ≤ ∑ x, ∑ y, tkernel N x y * (‖f x‖ * ‖g y‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
          exact mul_nonneg (mul_nonneg (tmass_pos N x).le (tmass_pos N y).le)
            (Finset.sum_nonneg fun k _ => by split_ifs <;> positivity)
      _ = ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), ∑ k ∈ range (N + 1),
          2 ^ k * ((if k ≤ (x : ℕ) then tmass N x * ‖f x‖ else 0) *
            (if k ≤ (y : ℕ) then tmass N y * ‖g y‖ else 0)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          unfold tkernel
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases a : k ≤ (x : ℕ) <;> by_cases b : k ≤ (y : ℕ) <;> simp [a, b]
          ring
      _ = _ := by
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hΦ]
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  refine hform.trans ?_
  set R : ℕ → ℝ := fun k => ∑ x : Fin (N + 1), tmass N x * (cellInd (tails N) j z x *
    (ind S k x * (avg (tails N) (fun x => tmass N x) k (fun y => ‖f y‖) x *
      avg (tails N) (fun x => tmass N x) k (fun y => ‖g y‖) x))) with hR
  have hav0 : ∀ (q : Fin (N + 1) → ℂ) (k : ℕ) (x : Fin (N + 1)),
      0 ≤ avg (tails N) (fun x => tmass N x) k (fun y => ‖q y‖) x := fun q k x =>
    avg_nonneg (tails N) (σ := fun x : Fin (N + 1) => tmass N x) (fun x => tmass_pos N x) fun _ _ => norm_nonneg _
  have hterm : ∀ k (x : Fin (N + 1)), 0 ≤ tmass N x * (cellInd (tails N) j z x *
    (ind S k x * (avg (tails N) (fun x => tmass N x) k (fun y => ‖f y‖) x *
      avg (tails N) (fun x => tmass N x) k (fun y => ‖g y‖) x))) := fun k x =>
    mul_nonneg (tmass_pos N x).le (mul_nonneg (cellInd_nonneg _ j z x)
      (mul_nonneg (ind_nonneg S k x) (mul_nonneg (hav0 f k x) (hav0 g k x))))
  have hR0 : ∀ k, 0 ≤ R k := fun k => Finset.sum_nonneg fun x _ => hterm k x
  have hdep : Icc j (tails N).depth = Ico j (N + 1) := by
    ext k; simp only [mem_Icc, mem_Ico, tails]; omega
  change _ ≤ 2 * ∑ k ∈ Icc j (tails N).depth, R k
  rw [hdep]
  rcases le_or_gt j (z : ℕ) with hz | hz
  · -- the cell of `z` is `{j, …, N}`
    have hsupp : ∀ q : Fin (N + 1) → ℂ,
        (∀ x, (tails N).code j x ≠ (tails N).code j z → q x = 0) → ∀ k ≤ j, Φ q k = Φ q j := by
      intro q hq k hk
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : j ≤ (x : ℕ)
      · rw [ite_eq_left hx, ite_eq_left (by omega)]
      · rw [ite_eq_right hx, hq x (by rw [ne_eq, tcode]; omega)]; simp
    have hRk : ∀ k ∈ Ico j (N + 1), R k = 2 ^ k * (Φ f k * Φ g k) := by
      intro k hk
      rw [mem_Ico] at hk
      have hav : ∀ (q : Fin (N + 1) → ℂ) (x : Fin (N + 1)), k ≤ (x : ℕ) →
          avg (tails N) (fun x => tmass N x) k (fun y => ‖q y‖) x = 2 ^ k * Φ q k := by
        intro q x hx
        unfold avg
        rw [tcsum_tail hx, tcsum_tail hx, tmass_sum N k (by omega), one_div, inv_pow, div_inv_eq_mul,
          mul_comm]
      have hterm2 : ∀ x : Fin (N + 1), tmass N x * (cellInd (tails N) j z x *
          (ind S k x * (avg (tails N) (fun x => tmass N x) k (fun y => ‖f y‖) x *
            avg (tails N) (fun x => tmass N x) k (fun y => ‖g y‖) x))) =
          (if k ≤ (x : ℕ) then tmass N x else 0) * (2 ^ k * Φ f k * (2 ^ k * Φ g k)) := by
        intro x
        by_cases hx : k ≤ (x : ℕ)
        · have h1 : cellInd (tails N) j z x = 1 := ite_eq_left (tcode.2 (by omega))
          have h2 : ind S k x = 1 := ite_eq_left (Or.inl hx)
          rw [h1, h2, hav f x hx, hav g x hx, ite_eq_left hx]; ring
        · rw [ite_eq_right hx, zero_mul]
          by_cases hkj : k = j
          · have h1 : cellInd (tails N) j z x = 0 := ite_eq_right (by rw [tcode]; omega)
            rw [h1]; ring
          · have h2 : ind S k x = 0 := ite_eq_right (by simp only [hS]; omega)
            rw [h2]; ring
      simp only [hR, hterm2]
      rw [← Finset.sum_mul, tmass_sum N k (by omega)]
      have : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination (2 ^ k * (Φ f k * Φ g k)) * this
    rw [Finset.sum_congr rfl hRk, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) (show j ≤ N + 1 by omega)]
    have h1 : ∑ k ∈ Ico 0 j, 2 ^ k * (Φ f k * Φ g k) ≤ 2 ^ j * (Φ f j * Φ g j) := by
      calc _ = (∑ k ∈ range j, 2 ^ k) * (Φ f j * Φ g j) := by
            rw [Finset.sum_mul, Finset.range_eq_Ico]
            refine Finset.sum_congr rfl fun k hk => ?_
            have := (mem_Ico.1 hk).2
            rw [hsupp f hf k (by omega), hsupp g hg k (by omega)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (geom_two j) (mul_nonneg (hΦ0 f j) (hΦ0 g j))
    have h2 : 2 ^ j * (Φ f j * Φ g j) ≤ ∑ k ∈ Ico j (N + 1), 2 ^ k * (Φ f k * Φ g k) :=
      Finset.single_le_sum (f := fun k => (2 : ℝ) ^ k * (Φ f k * Φ g k))
        (fun k _ => mul_nonneg (by positivity) (mul_nonneg (hΦ0 f k) (hΦ0 g k)))
        (mem_Ico.2 ⟨le_rfl, by omega⟩)
    linarith
  · -- the cell of `z` is a single point
    have hpt : ∀ q : Fin (N + 1) → ℂ,
        (∀ x, (tails N).code j x ≠ (tails N).code j z → q x = 0) → ∀ k,
          Φ q k = if k ≤ (z : ℕ) then tmass N z * ‖q z‖ else 0 := by
      intro q hq k
      simp only [hΦ]
      rw [Finset.sum_eq_single z]
      · intro y _ hy
        have : q y = 0 := hq y fun h => hy (Fin.ext (by rw [tcode] at h; omega))
        rw [this]; simp
      · intro h; exact absurd (Finset.mem_univ z) h
    have h1 : ∑ k ∈ range (N + 1), 2 ^ k * (Φ f k * Φ g k) ≤ tmass N z * (‖f z‖ * ‖g z‖) := by
      have e : ∀ k ∈ range (N + 1), 2 ^ k * (Φ f k * Φ g k) =
          if k < (z : ℕ) + 1 then 2 ^ k * (tmass N z * ‖f z‖ * (tmass N z * ‖g z‖)) else 0 := by
        intro k _
        rw [hpt f hf, hpt g hg]
        by_cases hk : k ≤ (z : ℕ)
        · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left (by omega)]
        · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right (by omega)]; simp
      rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
      have e2 : (range (N + 1)).filter (fun k => k < (z : ℕ) + 1) = range ((z : ℕ) + 1) := by
        ext k; simp only [mem_filter, mem_range]; have := z.2; omega
      rw [e2, ← Finset.sum_mul]
      have h2 := geom_two ((z : ℕ) + 1)
      have h3 : (2 : ℝ) ^ ((z : ℕ) + 1) * tmass N z = 1 := by
        unfold tmass; rw [ite_eq_left (by omega), ← mul_pow]; norm_num
      have h4 := (tmass_pos N z).le
      calc _ ≤ 2 ^ ((z : ℕ) + 1) * (tmass N z * ‖f z‖ * (tmass N z * ‖g z‖)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by linear_combination (tmass N z * (‖f z‖ * ‖g z‖)) * h3
    have h5 : tmass N z * (‖f z‖ * ‖g z‖) ≤ R j := by
      have h6 := Finset.single_le_sum (fun x _ => hterm j x) (Finset.mem_univ z)
      refine le_trans (le_of_eq ?_) h6
      have h7 : cellInd (tails N) j z z = 1 := ite_eq_left rfl
      have h8 : ind S j z = 1 := ite_eq_left (Or.inr rfl)
      have h9 : ∀ q : Fin (N + 1) → ℂ,
          avg (tails N) (fun x => tmass N x) j (fun y => ‖q y‖) z = ‖q z‖ := fun q => by
        unfold avg
        rw [tcsum_point hz, tcsum_point hz, mul_div_cancel_left₀ _ (tmass_pos N z).ne']
      rw [h7, h8, h9, h9]; ring
    have h10 : R j ≤ ∑ k ∈ Ico j (N + 1), R k :=
      Finset.single_le_sum (fun k _ => hR0 k) (mem_Ico.2 ⟨le_rfl, by omega⟩)
    linarith [hR0 j]

theorem tdoubling (N : ℕ) : Doubling (tails N) (fun x => tmass N x) 2 := by
  intro k hk x
  have hk' : k < N := hk
  rcases lt_trichotomy (x : ℕ) k with h | h | h
  · rw [tcsum_point h, tcsum_point (by omega)]; linarith [tmass_pos N x]
  · rw [tcsum_tail (by omega), tmass_sum N k (by omega), tcsum_point (by omega)]
    unfold tmass; rw [ite_eq_left (by omega), h, pow_succ]; linarith
  · rw [tcsum_tail (by omega), tmass_sum N k (by omega), tcsum_tail (by omega),
      tmass_sum N (k + 1) (by omega), pow_succ]; linarith

/-- The measure itself, regarded as a weight, has `A₂` constant at most the number of points. -/
theorem scalarA2_self {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}
    (hσ : ∀ x, 0 < σ x) : ScalarA2 F σ σ (Fintype.card X) := by
  refine ⟨hσ, fun k _ x => ?_⟩
  have hM := csum_pos F hσ k x
  have h1 : avg F σ k σ x ≤ csum F k σ x := by
    rw [← avg_const F hσ k (csum F k σ x) x]
    refine avg_mono F hσ fun y hy => ?_
    have := Finset.single_le_sum (f := fun u => if F.code k u = F.code k x then σ u else 0)
      (fun u _ => by split_ifs; exacts [(hσ u).le, le_rfl]) (Finset.mem_univ y)
    simp only [ite_eq_left hy] at this
    exact this
  have h2 : avg F σ k (fun y => 1 / σ y) x ≤ Fintype.card X / csum F k σ x := by
    unfold avg
    refine div_le_div_of_nonneg_right ?_ hM.le
    unfold csum
    calc _ ≤ ∑ _y : X, (1 : ℝ) := Finset.sum_le_sum fun y _ => by
          beta_reduce; rw [mul_one_div_cancel (hσ y).ne']; split_ifs <;> norm_num
      _ = _ := by simp
  calc _ ≤ csum F k σ x * (Fintype.card X / csum F k σ x) :=
        mul_le_mul h1 h2 (avg_nonneg F hσ fun y _ => (one_div_pos.2 (hσ y)).le) hM.le
    _ = _ := mul_div_cancel₀ _ hM.ne'

theorem tbmo (N : ℕ) : BloomBMO (tails N) (fun x => tmass N x) (fun _ => 1)
    (fun x => ((x : ℕ) : ℝ)) 2 := by
  intro k hk x
  have hσ : ∀ x : Fin (N + 1), 0 < tmass N x := fun x => tmass_pos N x
  have hk' : k ≤ N := hk
  rw [avg_const _ hσ, mul_one]
  rcases le_or_gt k (x : ℕ) with h | h
  · set c := avg (tails N) (fun x => tmass N x) k (fun x => ((x : ℕ) : ℝ)) x with hc
    have h1 : avg (tails N) (fun x => tmass N x) k (fun y => ((y : ℕ) : ℝ) + -(k : ℝ)) x ≤ 1 := by
      unfold avg
      rw [tcsum_tail h, tcsum_tail h, tmass_sum N k hk', div_le_one (by positivity)]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (tmoment_sum N k hk')
      split_ifs <;> ring
    have h2 := h1
    rw [avg_add, avg_const _ hσ, ← hc] at h2
    have h3 : (k : ℝ) ≤ c := by
      rw [hc, ← avg_const (tails N) hσ k (k : ℝ) x]
      refine avg_mono _ hσ fun y hy => ?_
      rw [tcode] at hy
      exact_mod_cast (show k ≤ (y : ℕ) by omega)
    calc _ ≤ avg (tails N) (fun x => tmass N x) k
          (fun y => (((y : ℕ) : ℝ) + -(k : ℝ)) + (c - k)) x := by
          refine avg_mono _ hσ fun y hy => ?_
          unfold osc
          rw [avg_meas (tails N) _ k _ y x hy, ← hc]
          rw [tcode] at hy
          have : (k : ℝ) ≤ ((y : ℕ) : ℝ) := by exact_mod_cast (show k ≤ (y : ℕ) by omega)
          rw [abs_le]; constructor <;> linarith
      _ ≤ 2 := by rw [avg_add, avg_const _ hσ]; linarith
  · unfold avg
    rw [tcsum_point h, tcsum_point h]
    have : osc (tails N) (fun x => tmass N x) (fun x => ((x : ℕ) : ℝ)) k x = 0 := by
      unfold osc avg
      rw [tcsum_point h, tcsum_point h, mul_div_cancel_left₀ _ (hσ x).ne', sub_self, abs_zero]
    rw [this]; simp

theorem card_filter_fin (n a : ℕ) (p : ℕ → Prop) [DecidablePred p] (s : Finset ℕ)
    (hs : (range n).filter p = s) (hc : s.card = a) :
    ∑ x : Fin n, (if p x then (1 : ℝ) else 0) = a := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if p x then (1 : ℝ) else 0) n, Finset.sum_boole, hs, hc]

/-- **Sharpness.**  In the bound for iterated commutators of order `m` the power `m + 1` of the
`A₂` constant (for equal weights) is optimal. -/
theorem bloom_sharp (m M : ℕ) (hM : 1 ≤ M) :
    ∃ (𝓢 : System) (w b : 𝓢.X → ℝ) (f g : 𝓢.X → ℂ),
      Doubling 𝓢.filt 𝓢.meas 2 ∧ LocalSparse 𝓢.filt 𝓢.meas 𝓢.kernel 1 2 3 ∧
      ScalarA2 𝓢.filt 𝓢.meas w (4 * M) ∧ BloomBMO 𝓢.filt 𝓢.meas (fun _ => 1) b 2 ∧
      0 < wnorm 𝓢.meas w (fun x => ‖f x‖) ∧ 0 < wnorm 𝓢.meas (fun x => 1 / w x) (fun x => ‖g x‖) ∧
      (M : ℝ) ^ (m + 1) / 2 * (wnorm 𝓢.meas w (fun x => ‖f x‖) *
        wnorm 𝓢.meas (fun x => 1 / w x) fun x => ‖g x‖) ≤ ‖cform 𝓢.kernel b m f g‖ := by
  classical
  set N := 3 * M with hN
  have hσ : ∀ x : Fin (N + 1), 0 < tmass N x := fun x => tmass_pos N x
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let f : Fin (N + 1) → ℝ := fun x => if 2 * M ≤ (x : ℕ) then 1 / tmass N x else 0
  let g : Fin (N + 1) → ℝ := fun x => if (x : ℕ) ≤ M then 1 else 0
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    simp only [f]; split_ifs
    · exact (one_div_pos.2 (hσ x)).le
    · exact le_rfl
  have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [g]; split_ifs <;> norm_num
  have cf : ∑ x : Fin (N + 1), (if 2 * M ≤ (x : ℕ) then (1 : ℝ) else 0) = (M + 1 : ℕ) :=
    card_filter_fin (N + 1) (M + 1) (fun x => 2 * M ≤ x) (Ico (2 * M) (N + 1))
      (by ext k; simp only [mem_filter, mem_range, mem_Ico]; omega) (by rw [Nat.card_Ico]; omega)
  have cg : ∑ x : Fin (N + 1), (if (x : ℕ) ≤ M then (1 : ℝ) else 0) = (M + 1 : ℕ) :=
    card_filter_fin (N + 1) (M + 1) (fun x => x ≤ M) (range (M + 1))
      (by ext k; simp only [mem_filter, mem_range]; omega) (Finset.card_range _)
  have nf : wnorm (fun x : Fin (N + 1) => tmass N x) (fun x => tmass N x)
      (fun x => ‖((f x : ℝ) : ℂ)‖) = √((M + 1 : ℕ) : ℝ) := by
    unfold wnorm; rw [← cf]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have := (hσ x).ne'
    beta_reduce
    rw [Complex.norm_real, Real.norm_of_nonneg (hf0 x)]
    simp only [f]; split_ifs
    · field_simp
    · ring
  have ng : wnorm (fun x : Fin (N + 1) => tmass N x) (fun x => 1 / tmass N x)
      (fun x => ‖((g x : ℝ) : ℂ)‖) = √((M + 1 : ℕ) : ℝ) := by
    unfold wnorm; rw [← cg]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have := (hσ x).ne'
    beta_reduce
    rw [Complex.norm_real, Real.norm_of_nonneg (hg0 x)]
    simp only [g]; split_ifs
    · field_simp
    · ring
  refine ⟨{ X := Fin (N + 1), filt := tails N, meas := fun x => tmass N x, meas_pos := hσ,
            kernel := fun x y => ((tkernel N x y : ℝ) : ℂ) },
    fun x => tmass N x, fun x => ((x : ℕ) : ℝ), fun x => ((f x : ℝ) : ℂ), fun x => ((g x : ℝ) : ℂ),
    tdoubling N, tlocalSparse N, ?_, tbmo N, ?_, ?_, ?_⟩
  · refine (scalarA2_self (tails N) hσ).mono _ ?_
    rw [Fintype.card_fin, hN]; push_cast; linarith
  · rw [nf]; positivity
  · rw [ng]; positivity
  rw [nf, ng, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have e : cform (fun x y : Fin (N + 1) => ((tkernel N x y : ℝ) : ℂ)) (fun x => ((x : ℕ) : ℝ)) m
      (fun x => ((f x : ℝ) : ℂ)) (fun x => ((g x : ℝ) : ℂ)) =
      (-1) ^ m * ((∑ x : Fin (N + 1), ∑ y : Fin (N + 1),
        tkernel N x y * ((((x : ℕ) : ℝ) - (y : ℕ)) ^ m * (f x * g y)) : ℝ) : ℂ) := by
    unfold cform
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : (((y : ℕ) : ℂ) - ((x : ℕ) : ℂ)) ^ m = (-1) ^ m * (((x : ℕ) : ℂ) - ((y : ℕ) : ℂ)) ^ m := by
      rw [← mul_pow]; congr 1; ring
    rw [this]; ring
  have lower : (M : ℝ) ^ m / 2 * (((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) ≤
      ∑ x : Fin (N + 1), ∑ y : Fin (N + 1),
        tkernel N x y * ((((x : ℕ) : ℝ) - (y : ℕ)) ^ m * (f x * g y)) := by
    nth_rewrite 1 [← cf]
    rw [← cg, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hx : 2 * M ≤ (x : ℕ)
    swap
    · simp [f, hx]
    by_cases hy : (y : ℕ) ≤ M
    swap
    · simp [g, hy]
    simp only [f, g, ite_eq_left hx, ite_eq_left hy, mul_one]
    have h1 : (M : ℝ) ≤ ((x : ℕ) : ℝ) - (y : ℕ) := by
      have : ((2 * M : ℕ) : ℝ) ≤ ((x : ℕ) : ℝ) := by exact_mod_cast hx
      have h' : ((y : ℕ) : ℝ) ≤ M := by exact_mod_cast hy
      push_cast at this; linarith
    have h2 : (2 : ℝ) ^ (y : ℕ) ≤
        ∑ k ∈ range (N + 1), if k ≤ (x : ℕ) ∧ k ≤ (y : ℕ) then (2 : ℝ) ^ k else 0 := by
      have := Finset.single_le_sum (f := fun k => if k ≤ (x : ℕ) ∧ k ≤ (y : ℕ) then (2 : ℝ) ^ k else 0)
        (fun k _ => by split_ifs <;> positivity) (mem_range.2 y.2)
      rwa [ite_eq_left ⟨by omega, le_rfl⟩] at this
    have h3 : tmass N y * 2 ^ (y : ℕ) = 1 / 2 := by
      unfold tmass; rw [ite_eq_left (by omega), pow_succ, mul_right_comm, ← mul_pow]; norm_num
    have h4 : 1 / 2 ≤ tkernel N x y * (1 / tmass N x) := by
      unfold tkernel
      have := (hσ x).ne'
      calc (1 : ℝ) / 2 = tmass N y * 2 ^ (y : ℕ) := h3.symm
        _ ≤ tmass N y * _ := mul_le_mul_of_nonneg_left h2 (hσ y).le
        _ = _ := by field_simp
    have h5 : (M : ℝ) ^ m ≤ (((x : ℕ) : ℝ) - (y : ℕ)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    calc (M : ℝ) ^ m / 2 = (M : ℝ) ^ m * (1 / 2) := by ring
      _ ≤ (((x : ℕ) : ℝ) - (y : ℕ)) ^ m * (tkernel N x y * (1 / tmass N x)) :=
          mul_le_mul h5 h4 (by norm_num) (pow_nonneg (by linarith) m)
      _ = _ := by ring
  have hpos : 0 ≤ (M : ℝ) ^ m / 2 * (((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by positivity
  change _ ≤ ‖cform (fun x y : Fin (N + 1) => ((tkernel N x y : ℝ) : ℂ)) (fun x => ((x : ℕ) : ℝ)) m
      (fun x => ((f x : ℝ) : ℂ)) (fun x => ((g x : ℝ) : ℂ))‖
  rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (hpos.trans lower)]
  refine le_trans ?_ lower
  have h6 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h7 : 0 ≤ (M : ℝ) ^ m / 2 * ((M + 1 : ℕ) : ℝ) := by positivity
  calc (M : ℝ) ^ (m + 1) / 2 * ((M + 1 : ℕ) : ℝ) = (M : ℝ) ^ m / 2 * ((M + 1 : ℕ) : ℝ) * M := by
        rw [pow_succ]; ring
    _ ≤ (M : ℝ) ^ m / 2 * ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h6 h7
    _ = _ := by ring

end SparseMatrixBloom
