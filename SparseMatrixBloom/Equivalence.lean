import SparseMatrixBloom.Bloom

/-!
# Equivalence of the domination principles

For a family of forms on finite filtrations with a common doubling constant, the scalar weighted
bounds, sparse domination, the matrix weighted bounds, the two-weight bounds for first commutators
and the one-weight bounds for commutators with indicators are equivalent.
-/

open Finset

namespace SparseMatrixBloom

/-- A finite filtered space with a positive measure and a bilinear form. -/
structure System where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  filt : Filt X
  meas : X → ℝ
  meas_pos : ∀ x, 0 < meas x
  kernel : X → X → ℂ

attribute [instance] System.fin System.dec

/-- **Equivalence of five domination principles**, uniformly over a family of systems with doubling
constant `D` whose kernels satisfy `|L(x,x)| ≤ c σ(x)`.  In the last condition the order `m ≥ 1` of
the commutator is arbitrary but fixed. -/
theorem domination_tfae {A : Type*} (𝓢 : A → System) {D c : ℝ} (hD1 : 1 ≤ D) (hc : 0 ≤ c)
    (hD : ∀ a, Doubling (𝓢 a).filt (𝓢 a).meas D)
    (hdiag : ∀ a x, ‖(𝓢 a).kernel x x‖ ≤ c * (𝓢 a).meas x) {m : ℕ} (hm : 1 ≤ m) :
    List.TFAE [
      ∃ φ : ℝ → ℝ, (∀ K, 0 ≤ φ K) ∧ ∀ a, ScalarBound (𝓢 a).filt (𝓢 a).meas (𝓢 a).kernel φ,
      ∀ t : ℝ, 1 < t → ∃ C Λ : ℝ, 0 ≤ C ∧ 0 ≤ Λ ∧
        ∀ a, LocalSparse (𝓢 a).filt (𝓢 a).meas (𝓢 a).kernel t C Λ,
      ∀ n : ℕ, ∃ ψ : ℝ → ℝ, (∀ K, 0 ≤ ψ K) ∧
        ∀ a, MatrixBound (𝓢 a).filt (𝓢 a).meas (𝓢 a).kernel (Fin (n + 1)) ψ,
      ∃ χ : ℝ → ℝ, (∀ K, 0 ≤ χ K) ∧ ∀ a, BloomBound (𝓢 a).filt (𝓢 a).meas (𝓢 a).kernel χ,
      ∃ χ : ℝ → ℝ, (∀ K, 0 ≤ χ K) ∧
        ∀ a, IndicatorBound (𝓢 a).filt (𝓢 a).meas (𝓢 a).kernel m χ] := by
  tfae_have 1 → 2 := by
    rintro ⟨φ, hφ, h⟩ t ht
    exact ⟨_, 4, mul_nonneg (by norm_num) (hφ _), by norm_num, fun a =>
      localSparse_of_scalarBound _ (𝓢 a).meas_pos (h a) ht (hφ _)⟩
  tfae_have 2 → 3 := by
    intro h n
    have key : ∀ K : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ a (W : (𝓢 a).X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        MatrixA2 (𝓢 a).filt (𝓢 a).meas W K → ∀ f g : (𝓢 a).X → Fin (n + 1) → ℂ,
          ‖mform (𝓢 a).kernel f g‖ ≤
            M * (mnorm (𝓢 a).meas W f * mnorm (𝓢 a).meas (fun x => (W x)⁻¹) g) := by
      intro K
      by_cases hK : 1 ≤ K
      · have hDK : 1 ≤ D * K := one_le_mul_of_one_le_of_one_le hD1 hK
        have ht : 1 < order D K := by
          unfold order; rw [lt_div_iff₀ (by nlinarith)]; linarith
        obtain ⟨C, Λ, hC, hΛ, hs⟩ := h _ ht
        refine ⟨9728 * (C * Λ) * ((Fintype.card (Fin (n + 1)) : ℝ) ^ 2 * D) * K ^ (3 / 2 : ℝ),
          ?_, fun a W hW f g => matrixBound_of_localSparse _ (𝓢 a).meas_pos hD1 (hD a) hC hΛ hW
            (hs a) f g⟩
        have : 0 ≤ K ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
        have : 0 ≤ D := by linarith
        positivity
      · refine ⟨0, le_rfl, fun a W hW f g => ?_⟩
        rcases isEmpty_or_nonempty (𝓢 a).X with hX | ⟨⟨x0⟩⟩
        · simp [mform]
        · exact absurd (hW.one_le _ (𝓢 a).meas_pos x0) hK
    choose ψ h0 h1 using key
    exact ⟨ψ, h0, fun a W K hW => h1 K a W hW⟩
  tfae_have 3 → 4 := by
    intro h
    obtain ⟨ψ, h0, h1⟩ := h 1
    exact ⟨_, fun K => h0 _, fun a => bloomBound_of_matrixBound _ (𝓢 a).meas_pos hD1 (hD a) (h1 a)⟩
  tfae_have 4 → 5 := by
    rintro ⟨χ, h0, h1⟩
    exact ⟨_, fun K => mul_nonneg zero_le_two (h0 K), fun a =>
      indicatorBound_of_bloomBound _ (𝓢 a).meas_pos h0 (h1 a) hm⟩
  tfae_have 5 → 1 := by
    rintro ⟨χ, h0, h1⟩
    exact ⟨_, fun K => add_nonneg (mul_nonneg (by norm_num) (h0 K)) hc, fun a =>
      scalarBound_of_indicatorBound _ (𝓢 a).meas_pos h0 (h1 a) (hdiag a)⟩
  tfae_finish

end SparseMatrixBloom
