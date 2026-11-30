/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Algebra of the Gaussian test in Proposition 1.13 of
the companion paper *Lower bounds for sum–difference exponents*.
The entropy supremum and its equality case are proved in
`SumDifference.CovarianceOptimization` and `SumDifference.GaussianOptimizer`.
-/
namespace Entropy

def hexagonalForm (a b : ℝ) : ℝ := a ^ 2 - a * b + b ^ 2

theorem hexagonalForm_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < hexagonalForm a b := by
  unfold hexagonalForm
  rcases h with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a - 2 * b)]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2 * a - b)]

theorem three_square_bounds (a b : ℝ) :
    -(hexagonalForm a b) ≤ 3 * b * (b - a) ∧
    -(hexagonalForm a b) ≤ 3 * a * (a - b) ∧
    -(hexagonalForm a b) ≤ 3 * a * b := by
  unfold hexagonalForm
  constructor
  · nlinarith [sq_nonneg (a - 2 * b)]
  constructor
  · nlinarith [sq_nonneg (2 * a - b)]
  · nlinarith [sq_nonneg (a + b)]

/-- The three normalized fractions in the Gaussian gradient are at least −1/3. -/
theorem normalized_three_bounds {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    -(1 / 3 : ℝ) ≤ b * (b - a) / hexagonalForm a b ∧
    -(1 / 3 : ℝ) ≤ a * (a - b) / hexagonalForm a b ∧
    -(1 / 3 : ℝ) ≤ a * b / hexagonalForm a b := by
  have hQ := hexagonalForm_pos h
  have hs := three_square_bounds a b
  constructor
  · apply (le_div_iff₀ hQ).2; nlinarith [hs.1]
  constructor
  · apply (le_div_iff₀ hQ).2; nlinarith [hs.2.1]
  · apply (le_div_iff₀ hQ).2; nlinarith [hs.2.2]

theorem multiplier_lower_bound {β t : ℝ} (hβ : β ≤ 2)
    (ht : -(1 / 3 : ℝ) ≤ t) :
    β - 4 / 3 ≤ (2 / 3 : ℝ) * (β - 1) + (2 - β) * t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (show 0 ≤ t + 1 / 3 by linarith)]

/-- All three multipliers are nonnegative throughout the closed interval 4/3 ≤ β ≤ 2. -/
theorem gaussian_multipliers_nonneg {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hlo : 4 / 3 ≤ β) (hhi : β ≤ 2) :
    0 ≤ (2 / 3 : ℝ) * (β - 1) + (2 - β) * (b * (b - a) / hexagonalForm a b) ∧
    0 ≤ (2 / 3 : ℝ) * (β - 1) + (2 - β) * (a * (a - b) / hexagonalForm a b) ∧
    0 ≤ (2 / 3 : ℝ) * (β - 1) + (2 - β) * (a * b / hexagonalForm a b) := by
  have ht := normalized_three_bounds h
  exact ⟨le_trans (by linarith) (multiplier_lower_bound hhi ht.1),
    le_trans (by linarith) (multiplier_lower_bound hhi ht.2.1),
    le_trans (by linarith) (multiplier_lower_bound hhi ht.2.2)⟩

theorem gaussian_form_evaluation (a b : ℝ) :
    b ^ 2 + 2 * (-(1 / 2 : ℝ)) * a * b + a ^ 2 = hexagonalForm a b := by
  unfold hexagonalForm
  ring

theorem balanced_scale_cancellation (β L : ℝ) :
    (2 - β) * L + (β - 1) * (2 * L) - β * L = 0 := by ring

end Entropy
