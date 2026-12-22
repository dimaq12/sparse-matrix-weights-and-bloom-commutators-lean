import SparseMatrixBloom.Domination

/-!
# Scalar `A₂` weights

Weighted bounds with a control on the `A₂` constant imply domination by sparse forms, and sparse
forms are bounded on weighted spaces with a linear dependence on the `A₂` constant.
-/

open Finset

namespace SparseMatrixBloom

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Filt X) {σ : X → ℝ}

/-- The weighted `L²` norm. -/
noncomputable def wnorm (σ w : X → ℝ) (f : X → ℝ) : ℝ := √(∑ x, σ x * (w x * f x ^ 2))

/-- The scalar `A₂` condition on the cells of `F`, with constant `K`. -/
structure ScalarA2 (σ w : X → ℝ) (K : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  bound : ∀ k ≤ F.depth, ∀ x, avg F σ k w x * avg F σ k (fun y => 1 / w y) x ≤ K

theorem ScalarA2.mono {w : X → ℝ} {K K' : ℝ} (h : ScalarA2 F σ w K) (hK : K ≤ K') :
    ScalarA2 F σ w K' := ⟨h.pos, fun k hk x => (h.bound k hk x).trans hK⟩

theorem ScalarA2.inv {w : X → ℝ} {K : ℝ} (h : ScalarA2 F σ w K) :
    ScalarA2 F σ (fun x => 1 / w x) K :=
  ⟨fun x => one_div_pos.2 (h.pos x), fun k hk x => by
    simp only [one_div_one_div]; rw [mul_comm]; exact h.bound k hk x⟩

theorem ScalarA2.one_le (hσ : ∀ x, 0 < σ x) {w : X → ℝ} {K : ℝ} (h : ScalarA2 F σ w K) (x : X) :
    1 ≤ K := by
  have h1 := h.bound F.depth le_rfl x
  rw [avg_depth F hσ, avg_depth F hσ, mul_one_div_cancel (h.pos x).ne'] at h1
  exact h1

theorem ScalarA2.smul {w : X → ℝ} {K c : ℝ} (hc : 0 < c) (h : ScalarA2 F σ w K) :
    ScalarA2 F σ (fun x => c * w x) K := by
  refine ⟨fun x => mul_pos hc (h.pos x), fun k hk x => ?_⟩
  have e : (fun y => 1 / (c * w y)) = fun y => c⁻¹ * (1 / w y) := by
    funext y; rw [one_div, one_div, mul_inv]
  rw [e, avg_smul, avg_smul]
  have := h.bound k hk x
  calc _ = (c * c⁻¹) * (avg F σ k w x * avg F σ k (fun y => 1 / w y) x) := by ring
    _ ≤ K := by rw [mul_inv_cancel₀ hc.ne', one_mul]; exact this

omit [DecidableEq X] in
theorem sum_mul_le_wnorm (hσ : ∀ x, 0 < σ x) {w v : X → ℝ} (hw : ∀ x, 0 < w x)
    (hv : ∀ x, 0 < v x) (hwv : ∀ x, w x * v x = 1) (f g : X → ℝ) :
    ∑ x, σ x * (f x * g x) ≤ wnorm σ w f * wnorm σ v g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => √(σ x * w x) * f x)
    fun x => √(σ x * v x) * g x
  have e1 : ∀ x, √(σ x * w x) * f x * (√(σ x * v x) * g x) = σ x * (f x * g x) := fun x => by
    have : √(σ x * w x) * √(σ x * v x) = σ x := by
      rw [← Real.sqrt_mul (mul_pos (hσ x) (hw x)).le,
        show σ x * w x * (σ x * v x) = σ x ^ 2 * (w x * v x) by ring, hwv, mul_one,
        Real.sqrt_sq (hσ x).le]
    linear_combination (f x * g x) * this
  have e2 : ∀ x, (√(σ x * w x) * f x) ^ 2 = σ x * (w x * f x ^ 2) := fun x => by
    rw [mul_pow, Real.sq_sqrt (mul_pos (hσ x) (hw x)).le]; ring
  have e3 : ∀ x, (√(σ x * v x) * g x) ^ 2 = σ x * (v x * g x ^ 2) := fun x => by
    rw [mul_pow, Real.sq_sqrt (mul_pos (hσ x) (hv x)).le]; ring
  simp only [e1, e2, e3] at h
  exact h

omit [DecidableEq X] in
theorem wnorm_nonneg (σ w f : X → ℝ) : 0 ≤ wnorm σ w f := Real.sqrt_nonneg _

omit [DecidableEq X] in
theorem wnorm_sq (hσ : ∀ x, 0 < σ x) {w : X → ℝ} (hw : ∀ x, 0 < w x) (f : X → ℝ) :
    wnorm σ w f ^ 2 = ∑ x, σ x * (w x * f x ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hσ x).le (mul_nonneg (hw x).le (sq_nonneg _)))

/-- The form with matrix `L` is bounded on `L²(w)` with norm at most `φ K` for every weight with
`A₂` constant at most `K`. -/
def ScalarBound (σ : X → ℝ) (L : X → X → ℂ) (φ : ℝ → ℝ) : Prop :=
  ∀ (w : X → ℝ) (K : ℝ), ScalarA2 F σ w K → ∀ f g : X → ℂ,
    ‖form L f g‖ ≤ φ K * (wnorm σ w (fun x => ‖f x‖) * wnorm σ (fun x => 1 / w x) fun x => ‖g x‖)

/-- Quotients of powers of maximal functions are `A₂` weights. -/
theorem scalarA2_quotient (hσ : ∀ x, 0 < σ x) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1) {a b : X → ℝ}
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) :
    ScalarA2 F σ (fun x => mx F σ b 0 F.depth x ^ δ / mx F σ a 0 F.depth x ^ δ)
      ((1 / (1 - δ)) ^ 2) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hpos : ∀ {c : X → ℝ}, (∀ x, 0 < c x) → ∀ n x, 0 < mx F σ c 0 n x := fun hc n x =>
    (avg_pos F hσ (fun y => (hc y).le) rfl (hc x)).trans_le
      (by simpa using avg_le_mx F (σ := σ) _ 0 n (Nat.zero_le n) x)
  have key : ∀ {c d : X → ℝ}, (∀ x, 0 < c x) → (∀ x, 0 < d x) → ∀ k ≤ F.depth, ∀ z,
      avg F σ k (fun x => mx F σ d 0 F.depth x ^ δ / mx F σ c 0 F.depth x ^ δ) z ≤
        1 / (1 - δ) * (mx F σ d 0 k z ^ δ / mx F σ c 0 k z ^ δ) := by
    intro c d hc hd k hk z
    have h1 : avg F σ k (fun x => mx F σ d 0 F.depth x ^ δ / mx F σ c 0 F.depth x ^ δ) z ≤
        avg F σ k (fun x => (mx F σ c 0 k z ^ δ)⁻¹ * mx F σ d 0 F.depth x ^ δ) z := by
      refine avg_mono F hσ fun y hy => ?_
      have hm : mx F σ c 0 k z = mx F σ c 0 k y :=
        (mx_meas F (σ := σ) c 0 k y z (by simpa using hy)).symm
      rw [div_eq_mul_inv, mul_comm, hm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hpos hd _ y).le _)
      exact inv_anti₀ (Real.rpow_pos_of_pos (hpos hc k y) _)
        (Real.rpow_le_rpow (hpos hc k y).le (mx_mono F c 0 y hk) hδ0.le)
    refine h1.trans ?_
    rw [avg_smul]
    have h2 := avg_mx_rpow_le F hσ hδ0 hδ (fun x => (hd x).le)
      (fun x => avg_pos F hσ (fun y => (hd y).le) rfl (hd x)) k (F.depth - k) z
    rw [Nat.add_sub_cancel' hk] at h2
    calc _ ≤ (mx F σ c 0 k z ^ δ)⁻¹ * (1 / (1 - δ) * mx F σ d 0 k z ^ δ) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Real.rpow_nonneg (hpos hc k z).le _))
      _ = _ := by ring
  refine ⟨fun x => div_pos (Real.rpow_pos_of_pos (hpos hb _ x) _)
    (Real.rpow_pos_of_pos (hpos ha _ x) _), fun k hk z => ?_⟩
  simp only [one_div_div]
  have p1 : 0 < mx F σ a 0 k z ^ δ := Real.rpow_pos_of_pos (hpos ha k z) _
  have p2 : 0 < mx F σ b 0 k z ^ δ := Real.rpow_pos_of_pos (hpos hb k z) _
  have n2 : 0 ≤ avg F σ k (fun x => mx F σ a 0 F.depth x ^ δ / mx F σ b 0 F.depth x ^ δ) z :=
    avg_nonneg F hσ fun y _ => div_nonneg (Real.rpow_nonneg (hpos ha _ y).le _)
      (Real.rpow_nonneg (hpos hb _ y).le _)
  refine (mul_le_mul (key ha hb k hk z) (key hb ha k hk z) n2 (by positivity)).trans
    (le_of_eq ?_)
  field_simp

/-- **Weighted bounds imply domination by sparse forms**, with averages of any order `t > 1`. -/
theorem localSparse_of_scalarBound (hσ : ∀ x, 0 < σ x) {L : X → X → ℂ} {φ : ℝ → ℝ}
    (hL : ScalarBound F σ L φ) {t : ℝ} (ht : 1 < t) (hφ : 0 ≤ φ ((t / (t - 1)) ^ 2)) :
    LocalSparse F σ L t (4 * φ ((t / (t - 1)) ^ 2)) 4 := by
  intro j hj z f g hf hg
  have ht0 : 0 < t := by linarith
  set N := F.depth with hN
  let H : Bool → X → ℝ := fun i x => if i then ‖f x‖ ^ t else ‖g x‖ ^ t
  have hH : ∀ i x, 0 ≤ H i x := fun i x => by
    simp only [H]; split_ifs <;> exact Real.rpow_nonneg (norm_nonneg _) t
  have hHsupp : ∀ i x, F.code j x ≠ F.code j z → H i x = 0 := fun i x hx => by
    simp only [H]; split_ifs
    · rw [hf x hx, norm_zero, Real.zero_rpow ht0.ne']
    · rw [hg x hx, norm_zero, Real.zero_rpow ht0.ne']
  set S := Stop F σ (fun k _ => k = j) (fun i _ => H i) 4 with hS
  have hcar : Carleson F σ S 4 := by
    have := stop_carleson F (fun k _ => k = j) (fun (i : Bool) _ => H i) 4 hσ
      (by norm_num) (by norm_num) (fun i _ => hH i) (carleson_level F hσ j)
    norm_num at this; exact this
  refine ⟨S, hcar, ?_⟩
  set u : Bool → ℕ → X → ℝ := fun i k x => avg F σ k (H i) x ^ (1 / t) with hu
  have hu0 : ∀ i k x, 0 ≤ u i k x := fun i k x =>
    Real.rpow_nonneg (avg_nonneg F hσ fun y _ => hH i y) _
  set R := ∑ k ∈ Icc j N, ∑ x, σ x * (cellInd F j z x * (ind S k x *
    (u true k x * u false k x))) with hR
  have hgoal : ∑ k ∈ Icc j N, ∑ x, σ x * (cellInd F j z x * (ind S k x *
      (pavg F σ t k (fun y => ‖f y‖) x * pavg F σ t k (fun y => ‖g y‖) x))) = R := rfl
  rw [hgoal]
  -- the maximal function is controlled by the averages over the selected cells
  have hmax : ∀ i x, F.code j x = F.code j z →
      mx F σ (H i) 0 N x ^ (1 / t) ≤ 4 * ∑ k ∈ Icc j N, ind S k x * u i k x := by
    intro i x hx
    have hone : ∀ k ≤ N, ∃ l ∈ Icc j N, S l x ∧ avg F σ k (H i) x ≤ 4 * avg F σ l (H i) x := by
      intro k hk
      have hSj : S j x := by
        rcases j with _ | j
        · rfl
        · exact mem_of_initial F _ _ _ rfl
      rcases le_total j k with hjk | hjk
      · refine ⟨par F σ (fun k _ => k = j) (fun i _ => H i) 4 k x, mem_Icc.2 ⟨?_, ?_⟩,
          stop_par F _ _ _ k x, ?_⟩
        · have h1 := par_mono F (σ := σ) (fun k _ => k = j) (fun i _ => H i) 4 x hjk
          have h2 : par F σ (fun k _ => k = j) (fun i _ => H i) 4 j x = j := hSj
          simp only at h1; omega
        · exact (par_le F _ _ _ k x).trans hk
        · exact avg_le_of_par F (fun k _ => k = j) (fun i _ => H i) 4 hσ (by norm_num)
            (fun i _ => hH i) k x i
      · refine ⟨j, mem_Icc.2 ⟨le_rfl, hj⟩, hSj, ?_⟩
        have h1 : avg F σ k (H i) x ≤ avg F σ j (H i) x := by
          have e : csum F k (fun y => σ y * H i y) x = csum F j (fun y => σ y * H i y) x := by
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : F.code j y = F.code j x
            · rw [ite_eq_left hy, ite_eq_left (nested_le F hjk hy)]
            · have h0 := hHsupp i y fun h => hy (h.trans hx.symm)
              rw [ite_eq_right hy]; simp only [h0, mul_zero, ite_self]
          unfold avg
          rw [e]
          refine div_le_div_of_nonneg_left (Finset.sum_nonneg fun y _ => ?_) (csum_pos F hσ j x)
            (Finset.sum_le_sum fun y _ => ?_)
          · split_ifs
            · exact mul_nonneg (hσ y).le (hH i y)
            · exact le_rfl
          · by_cases hy : F.code j y = F.code j x
            · rw [ite_eq_left hy, ite_eq_left (nested_le F hjk hy)]
            · rw [ite_eq_right hy]; split_ifs
              · exact (hσ y).le
              · exact le_rfl
        have h2 : 0 ≤ avg F σ j (H i) x := avg_nonneg F hσ fun y _ => hH i y
        linarith
    set B := ∑ k ∈ Icc j N, ind S k x * u i k x with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => mul_nonneg (ind_nonneg S k x) (hu0 i k x)
    have h4 : mx F σ (H i) 0 N x ≤ 4 * B ^ t := by
      refine mx_le F _ 0 N fun k hk => ?_
      rw [zero_add]
      obtain ⟨l, hl, hSl, hle⟩ := hone k hk
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h5 : u i l x ≤ B := by
        have := Finset.single_le_sum (f := fun k => ind S k x * u i k x)
          (fun k _ => mul_nonneg (ind_nonneg S k x) (hu0 i k x)) hl
        simp only [show ind S l x = 1 from ite_eq_left hSl, one_mul] at this
        exact this
      calc avg F σ l (H i) x = u i l x ^ t := by
            simp only [hu]
            rw [← Real.rpow_mul (avg_nonneg F hσ fun y _ => hH i y), one_div_mul_cancel ht0.ne',
              Real.rpow_one]
        _ ≤ B ^ t := Real.rpow_le_rpow (hu0 i l x) h5 ht0.le
    calc _ ≤ (4 * B ^ t) ^ (1 / t) :=
          Real.rpow_le_rpow (mx_nonneg F hσ (hH i) 0 N x) h4 (by positivity)
      _ = 4 ^ (1 / t) * B := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hB0 t), ← Real.rpow_mul hB0,
            mul_one_div_cancel ht0.ne', Real.rpow_one]
      _ ≤ 4 * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          calc (4 : ℝ) ^ (1 / t) ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by rw [div_le_one ht0]; exact ht.le)
            _ = 4 := Real.rpow_one 4
  -- integration against the other function
  have hint : ∀ (q : X → ℂ) (i i' : Bool), (∀ x, H i x = ‖q x‖ ^ t) →
      (∀ x, F.code j x ≠ F.code j z → q x = 0) →
      ∑ x, σ x * (‖q x‖ * mx F σ (H i') 0 N x ^ (1 / t)) ≤
        4 * ∑ k ∈ Icc j N, ∑ x, σ x * (cellInd F j z x * (ind S k x * (u i k x * u i' k x))) := by
    intro q i i' hq hqs
    calc _ ≤ ∑ x, σ x * (‖q x‖ * (4 * ∑ k ∈ Icc j N, ind S k x * u i' k x)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : F.code j x = F.code j z
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmax i' x hx)
              (norm_nonneg _)) (hσ x).le
          · rw [hqs x hx]; simp
      _ = 4 * ∑ k ∈ Icc j N, ∑ x, σ x * (cellInd F j z x * ind S k x * u i' k x * ‖q x‖) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : F.code j x = F.code j z
          · simp only [cellInd, ite_eq_left hx, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          · rw [hqs x hx]; simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
          rw [mem_Icc] at hk
          have hm : Meas F k fun x => cellInd F j z x * ind S k x * u i' k x := fun x y hxy => by
            simp only [hu, (cellInd_meas F j z).mono F hk.1 x y hxy,
              ind_meas F hcar.meas k x y hxy, avg_meas F σ k _ x y hxy]
          rw [← sum_avg F hσ hm]
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hσ x).le
          have h6 : avg F σ k (fun y => ‖q y‖) x ≤ u i k x := by
            have := avg_le_pavg F hσ ht.le (k := k) (f := fun y => ‖q y‖) (fun _ => norm_nonneg _) x
            refine this.trans (le_of_eq ?_)
            simp only [pavg, hu, ← hq]
          calc _ ≤ cellInd F j z x * ind S k x * u i' k x * u i k x :=
                mul_le_mul_of_nonneg_left h6 (mul_nonneg (mul_nonneg (cellInd_nonneg F j z x)
                  (ind_nonneg S k x)) (hu0 i' k x))
            _ = _ := by ring
  -- the regularised weights
  set c := ∑ x, σ x * ‖f x‖ + ∑ x, σ x * ‖g x‖ with hc
  have hc0 : 0 ≤ c := add_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hσ x).le (norm_nonneg _))
    (Finset.sum_nonneg fun x _ => mul_nonneg (hσ x).le (norm_nonneg _))
  have hreg : ∀ τ : ℝ, 0 < τ → ‖form L f g‖ ≤ φ ((t / (t - 1)) ^ 2) * (4 * R + τ * c) := by
    intro τ hτ
    set θ := τ ^ t with hθ
    have hθ0 : 0 < θ := Real.rpow_pos_of_pos hτ t
    set U : Bool → X → ℝ := fun i x => mx F σ (fun y => H i y + θ) 0 N x ^ (1 / t) with hU
    have hUle : ∀ i x, U i x ≤ mx F σ (H i) 0 N x ^ (1 / t) + τ := by
      intro i x
      have h1 : mx F σ (fun y => H i y + θ) 0 N x ≤ mx F σ (H i) 0 N x + θ :=
        mx_le F _ 0 N fun k hk => by
          rw [avg_add, avg_const F hσ]
          exact add_le_add_left (avg_le_mx F _ 0 N hk x) θ
      have h2 : 0 ≤ mx F σ (fun y => H i y + θ) 0 N x :=
        mx_nonneg F hσ (fun y => add_nonneg (hH i y) hθ0.le) 0 N x
      calc U i x ≤ (mx F σ (H i) 0 N x + θ) ^ (1 / t) :=
            Real.rpow_le_rpow h2 h1 (by positivity)
        _ ≤ mx F σ (H i) 0 N x ^ (1 / t) + θ ^ (1 / t) :=
            Real.rpow_add_le_add_rpow (mx_nonneg F hσ (hH i) 0 N x) hθ0.le (by positivity)
              (by rw [div_le_one ht0]; exact ht.le)
        _ = _ := by rw [hθ, ← Real.rpow_mul hτ.le, mul_one_div_cancel ht0.ne', Real.rpow_one]
    have hUpos : ∀ i x, 0 < U i x := fun i x => Real.rpow_pos_of_pos
      ((avg_pos F hσ (fun y => add_nonneg (hH i y) hθ0.le) rfl
        (add_pos_of_nonneg_of_pos (hH i x) hθ0)).trans_le
          (by simpa using avg_le_mx F (σ := σ) (fun y => H i y + θ) 0 N (Nat.zero_le N) x)) _
    have hUge : ∀ i x (r : ℝ), 0 ≤ r → H i x = r ^ t → r ≤ U i x := by
      intro i x r hr he
      have h1 := avg_le_mx F (σ := σ) (fun y => H i y + θ) 0 N le_rfl x
      rw [zero_add, avg_depth F hσ] at h1
      calc r = (r ^ t) ^ (1 / t) := by
            rw [← Real.rpow_mul hr, mul_one_div_cancel ht0.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hr t) (by rw [← he]; linarith)
            (by positivity)
    have hA2 := scalarA2_quotient F hσ (δ := 1 / t) (by positivity)
      (by rw [div_lt_one ht0]; exact ht) (a := fun y => H true y + θ) (b := fun y => H false y + θ)
      (fun x => add_pos_of_nonneg_of_pos (hH _ x) hθ0)
      fun x => add_pos_of_nonneg_of_pos (hH _ x) hθ0
    have hconst : 1 / (1 - 1 / t) = t / (t - 1) := by
      have : t - 1 ≠ 0 := by linarith
      field_simp
    rw [hconst] at hA2
    have hmain := hL _ _ hA2 f g
    have hpart : ∀ (q : X → ℂ) (i i' : Bool), (∀ x, H i x = ‖q x‖ ^ t) →
        (∀ x, F.code j x ≠ F.code j z → q x = 0) → ∑ x, σ x * ‖q x‖ ≤ c →
        (∑ k ∈ Icc j N, ∑ x, σ x * (cellInd F j z x * (ind S k x * (u i k x * u i' k x))) = R) →
        wnorm σ (fun x => U i' x / U i x) (fun x => ‖q x‖) ≤ √(4 * R + τ * c) := by
      intro q i i' hq hqs hqc hRR
      refine Real.sqrt_le_sqrt ?_
      calc _ ≤ ∑ x, σ x * (‖q x‖ * U i' x) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hσ x).le
            have h1 := hUge i x ‖q x‖ (norm_nonneg _) (hq x)
            rw [div_mul_eq_mul_div, div_le_iff₀ (hUpos i x)]
            nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (hUpos i' x).le
              (norm_nonneg (q x)))]
        _ ≤ ∑ x, σ x * (‖q x‖ * (mx F σ (H i') 0 N x ^ (1 / t) + τ)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hUle i' x) (norm_nonneg _)) (hσ x).le
        _ = ∑ x, σ x * (‖q x‖ * mx F σ (H i') 0 N x ^ (1 / t)) + τ * ∑ x, σ x * ‖q x‖ := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ ≤ 4 * R + τ * c := by
            have := hint q i i' hq hqs
            rw [hRR] at this
            exact add_le_add this (mul_le_mul_of_nonneg_left hqc hτ.le)
    have hcf : ∑ x, σ x * ‖f x‖ ≤ c := le_add_of_nonneg_right
      (Finset.sum_nonneg fun x _ => mul_nonneg (hσ x).le (norm_nonneg _))
    have hcg : ∑ x, σ x * ‖g x‖ ≤ c := le_add_of_nonneg_left
      (Finset.sum_nonneg fun x _ => mul_nonneg (hσ x).le (norm_nonneg _))
    have p1 := hpart f true false (fun x => by simp [H]) hf hcf rfl
    have p2 := hpart g false true (fun x => by simp [H]) hg hcg
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring)
    have hRc : 0 ≤ 4 * R + τ * c := add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg
      fun k _ => Finset.sum_nonneg fun x _ => mul_nonneg (hσ x).le (mul_nonneg
        (cellInd_nonneg F j z x) (mul_nonneg (ind_nonneg S k x) (mul_nonneg (hu0 _ k x)
          (hu0 _ k x)))))) (mul_nonneg hτ.le hc0)
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hφ)
    have e : (fun x => 1 / (mx F σ (fun y => H false y + θ) 0 F.depth x ^ (1 / t) /
        mx F σ (fun y => H true y + θ) 0 F.depth x ^ (1 / t))) = fun x => U true x / U false x := by
      funext x; rw [one_div_div]
    rw [e]
    calc _ ≤ √(4 * R + τ * c) * √(4 * R + τ * c) :=
          mul_le_mul p1 p2 (wnorm_nonneg _ _ _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hRc
  -- removal of the regularisation
  set P := φ ((t / (t - 1)) ^ 2) with hP
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h7 := hreg (ε / (P * c + 1)) (by positivity)
  have h8 : P * (ε / (P * c + 1) * c) ≤ ε := by
    have : 0 ≤ P * c := mul_nonneg hφ hc0
    rw [show P * (ε / (P * c + 1) * c) = ε * (P * c) / (P * c + 1) by ring,
      div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The sparse form of two nonnegative functions. -/
noncomputable def sparseForm (σ : X → ℝ) (S : ℕ → X → Prop) (f g : X → ℝ) : ℝ :=
  ∑ k ∈ range (F.depth + 1), ∑ x, σ x * (ind S k x * (avg F σ k f x * avg F σ k g x))

/-- Averages with respect to a weighted measure. -/
theorem avg_weighted (hσ : ∀ x, 0 < σ x) {w : X → ℝ} (hw : ∀ x, 0 < w x) (k : ℕ) (f : X → ℝ)
    (x : X) : avg F σ k f x =
      avg F (fun y => σ y * w y) k (fun y => f y / w y) x * avg F σ k w x := by
  have h1 := csum_pos F hσ k x
  have h2 := csum_pos F (fun y => mul_pos (hσ y) (hw y)) k x
  have e : (fun y => σ y * w y * (f y / w y)) = fun y => σ y * f y := by
    funext y; have := (hw y).ne'; field_simp
  unfold avg
  rw [e]; field_simp

theorem maximal_two (hσ : ∀ x, 0 < σ x) {w : X → ℝ} (hw : ∀ x, 0 < w x) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    wnorm σ w (mx F (fun y => σ y * w y) (fun y => f y / w y) 0 n) ≤
      2 * wnorm σ (fun x => 1 / w x) f := by
  have h := maximal_Lp F (fun y => mul_pos (hσ y) (hw y)) one_lt_two
    (f := fun y => f y / w y) (fun y => div_nonneg (hf y) (hw y).le) 0 (h := fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => rfl) n
  norm_num at h
  unfold wnorm
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
    ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  calc _ = ∑ x, σ x * w x * mx F (fun y => σ y * w y) (fun y => f y / w y) 0 n x ^ 2 :=
        Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := h
    _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        have := (hw x).ne'; field_simp

/-- **Linear bound for sparse forms** in terms of the `A₂` constant. -/
theorem sparseForm_le (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} {Λ : ℝ} (hΛ : 0 < Λ)
    (hS : Carleson F σ S Λ) {w : X → ℝ} {K : ℝ} (hw : ScalarA2 F σ w K) {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    sparseForm F σ S f g ≤ 4 * Λ * K * (wnorm σ w f * wnorm σ (fun x => 1 / w x) g) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp [sparseForm, wnorm]
  have hK : 0 ≤ K := zero_le_one.trans (hw.one_le F hσ x0)
  have hv : ∀ x, 0 < 1 / w x := (hw.inv F).pos
  set A := mx F (fun y => σ y * (1 / w y)) (fun y => f y / (1 / w y)) 0 F.depth with hA
  set B := mx F (fun y => σ y * w y) (fun y => g y / w y) 0 F.depth with hB
  have hA0 : ∀ x, 0 ≤ A x := mx_nonneg F (fun y => mul_pos (hσ y) (hv y))
    (fun y => div_nonneg (hf y) (hv y).le) 0 _
  have hB0 : ∀ x, 0 ≤ B x := mx_nonneg F (fun y => mul_pos (hσ y) (hw.pos y))
    (fun y => div_nonneg (hg y) (hw.pos y).le) 0 _
  have h1 : sparseForm F σ S f g ≤ Λ * ∑ x, σ x * (K * (A x * B x)) := by
    refine hS.embed F hσ hΛ (a := fun k x => avg F σ k f x * avg F σ k g x)
      (fun k x y hxy => by simp only [avg_meas F σ k _ x y hxy])
      (fun x => mul_nonneg hK (mul_nonneg (hA0 x) (hB0 x))) fun k hk x => ?_
    rw [avg_weighted F hσ hv k f x, avg_weighted F hσ hw.pos k g x]
    have a1 := avg_le_mx F (σ := fun y => σ y * (1 / w y)) (fun y => f y / (1 / w y)) 0 F.depth hk x
    have b1 := avg_le_mx F (σ := fun y => σ y * w y) (fun y => g y / w y) 0 F.depth hk x
    rw [zero_add] at a1 b1
    have b0 : 0 ≤ avg F (fun y => σ y * w y) k (fun y => g y / w y) x :=
      avg_nonneg F (fun y => mul_pos (hσ y) (hw.pos y)) fun y _ => div_nonneg (hg y) (hw.pos y).le
    have n1 : 0 ≤ avg F σ k w x := avg_nonneg F hσ fun y _ => (hw.pos y).le
    have n2 : 0 ≤ avg F σ k (fun y => 1 / w y) x := avg_nonneg F hσ fun y _ => (hv y).le
    calc _ = (avg F σ k w x * avg F σ k (fun y => 1 / w y) x) *
          (avg F (fun y => σ y * (1 / w y)) k (fun y => f y / (1 / w y)) x *
            avg F (fun y => σ y * w y) k (fun y => g y / w y) x) := by ring
      _ ≤ K * (A x * B x) := mul_le_mul (hw.bound k hk x) (mul_le_mul a1 b1 b0 (hA0 x))
          (mul_nonneg ((avg_nonneg F (fun y => mul_pos (hσ y) (hv y)) fun y _ =>
            div_nonneg (hf y) (hv y).le)) b0) hK
  have h2 := sum_mul_le_wnorm hσ hv hw.pos (fun x => one_div_mul_cancel (hw.pos x).ne') A B
  have h3 : wnorm σ (fun x => 1 / w x) A ≤ 2 * wnorm σ w f := by
    have := maximal_two F hσ hv hf F.depth
    simpa only [one_div_one_div] using this
  have h4 : wnorm σ w B ≤ 2 * wnorm σ (fun x => 1 / w x) g := maximal_two F hσ hw.pos hg F.depth
  calc _ ≤ Λ * ∑ x, σ x * (K * (A x * B x)) := h1
    _ = Λ * K * ∑ x, σ x * (A x * B x) := by
        rw [mul_assoc, Finset.mul_sum (a := K)]
        congr 1; exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ Λ * K * (2 * wnorm σ w f * (2 * wnorm σ (fun x => 1 / w x) g)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul h3 h4 (wnorm_nonneg _ _ _)
          (mul_nonneg zero_le_two (wnorm_nonneg _ _ _)))) (mul_nonneg hΛ.le hK)
    _ = _ := by ring

/-- The averaging operator over a family of cells. -/
noncomputable def sparseOp (σ : X → ℝ) (S : ℕ → X → Prop) (f : X → ℝ) (x : X) : ℝ :=
  ∑ k ∈ range (F.depth + 1), ind S k x * avg F σ k f x

theorem sum_sparseOp (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} (hS : ∀ k, Meas F k (S k))
    (f g : X → ℝ) : ∑ x, σ x * (sparseOp F σ S f x * g x) = sparseForm F σ S f g := by
  unfold sparseOp sparseForm
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm : Meas F k fun x => ind S k x * avg F σ k f x := fun x y hxy => by
    simp only [ind_meas F hS k x y hxy, avg_meas F σ k f x y hxy]
  rw [← sum_avg F hσ hm g]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem sparseOp_nonneg (hσ : ∀ x, 0 < σ x) (S : ℕ → X → Prop) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : X) : 0 ≤ sparseOp F σ S f x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ind_nonneg S k x) (avg_nonneg F hσ fun y _ => hf y)

theorem sparseOp_le (hσ : ∀ x, 0 < σ x) {S : ℕ → X → Prop} {Λ : ℝ} (hΛ : 0 < Λ)
    (hS : Carleson F σ S Λ) {w : X → ℝ} {K : ℝ} (hw : ScalarA2 F σ w K) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) : wnorm σ w (sparseOp F σ S f) ≤ 4 * Λ * K * wnorm σ w f := by
  set A := sparseOp F σ S f with hA
  have hA0 : ∀ x, 0 ≤ A x := sparseOp_nonneg F hσ S hf
  have h1 := sparseForm_le F hσ hΛ hS hw hf (g := fun x => w x * A x)
    fun x => mul_nonneg (hw.pos x).le (hA0 x)
  rw [← sum_sparseOp F hσ hS.meas, ← hA] at h1
  have e1 : ∑ x, σ x * (A x * (w x * A x)) = wnorm σ w A ^ 2 := by
    rw [wnorm_sq hσ hw.pos]; exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : wnorm σ (fun x => 1 / w x) (fun x => w x * A x) = wnorm σ w A := by
    unfold wnorm; congr 1
    exact Finset.sum_congr rfl fun x _ => by have := (hw.pos x).ne'; field_simp
  rw [e1, e2] at h1
  rcases (wnorm_nonneg σ w A).eq_or_lt with h0 | h0
  · rw [← h0]
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
    · simp [wnorm]
    have hK := hw.one_le F hσ x0
    exact mul_nonneg (by positivity) (wnorm_nonneg _ _ _)
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

end SparseMatrixBloom
