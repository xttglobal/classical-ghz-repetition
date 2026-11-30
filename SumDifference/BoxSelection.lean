/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
noncomputable section
open scoped BigOperators Classical
namespace SumDifference.Homogenization
/-- Simultaneous large-output and small-cost selection uses a reduced
threshold. The conclusion follows from two finite sums. -/
theorem finite_select_output_cost {α : Type*} [DecidableEq α]
    (Ω : Finset α) (hΩ : Ω.Nonempty) (B C : α → ℝ) (b M U : ℝ)
    (hb : 0 < b) (hU : 0 < U)
    (hM : ∀ ω ∈ Ω, B ω ≤ M) (hC : ∀ ω ∈ Ω, 0 ≤ C ω)
    (hBsum : (Ω.card : ℝ)*b ≤ ∑ ω ∈ Ω, B ω)
    (hCsum : ∑ ω ∈ Ω, C ω ≤ (Ω.card : ℝ)*U) :
    ∃ ω ∈ Ω, b/2 ≤ B ω ∧ C ω ≤ 4*M*U/b := by
  let costScale : ℝ := b/(4*U)
  have hcostScale : 0 < costScale := by dsimp only [costScale]; positivity
  have he : costScale*U = b/4 := by dsimp only [costScale]; field_simp
  have hs : ∑ _ ∈ Ω, 3*b/4 ≤ ∑ ω ∈ Ω, (B ω-costScale*C ω) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    have hc := mul_le_mul_of_nonneg_left hCsum hcostScale.le
    rw [show costScale*((Ω.card : ℝ)*U) = (Ω.card : ℝ)*(costScale*U) by ring,he] at hc
    simp only [Finset.sum_const,nsmul_eq_mul]
    nlinarith
  obtain ⟨ω,hω,hscore⟩ := Finset.exists_le_of_sum_le hΩ hs
  refine ⟨ω,hω,?_,?_⟩
  · have hc := mul_nonneg hcostScale.le (hC ω hω)
    linarith
  · have hbound : costScale*C ω ≤ M := by linarith [hM ω hω]
    have hc : b*C ω ≤ 4*U*M := by
      have hx := (div_le_iff₀ (show 0 < 4*U by positivity)).mp
        (show b*C ω/(4*U) ≤ M by simpa only [costScale,div_mul_eq_mul_div] using hbound)
      nlinarith
    apply (le_div_iff₀ hb).mpr
    nlinarith
end SumDifference.Homogenization
