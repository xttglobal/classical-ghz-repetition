/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZBallBinomial
import SumDifference.GHZBallGeometryEstimates
import SumDifference.GHZBallTransfer
import SumDifference.GHZQuadraticResponse

/-! The finite separation for unrestricted repeated GHZ and the degrees of its optimizers. -/
namespace SumDifference.GHZBallPaper
open GHZBallGeometry GHZBallBinomial GHZQuadraticResponse EndpointGHZ
noncomputable section
set_option maxRecDepth 10000

theorem finite_lower (n : ℕ) :
    2 * Real.sqrt 3 / (9 * Real.sqrt (2 * Real.pi * ((n:ℝ)+3))) *
      (Real.sqrt 3 / 2)^(n+1) ≤ (GHZRate.W (n+1):ℝ)/4^(n+1) :=
  (successProbability_scaled_lower n).trans (GHZBallTransfer.ball_probability _)

theorem odd_ball_probability (k : ℕ) :
    successProbability (2*k+1) = 3*(tail k).eval (1/4) := by
  have H (t : ℝ) : profile (2*k) t=(1-t^2)^k := by
    simp [profile]
  rw [successProbability_succ]
  simp_rw [H]
  rw [cap_ratio]
  have ratio := unitVolume_succ_eq_integral (2*k)
  simp_rw [H] at ratio
  field_simp [(unitVolume_pos (2*k+1)).ne']
  rw [ratio]; ring

theorem odd_wins (k : ℕ) : (4/9:ℝ)*(numerator k:ℝ) ≤ (GHZRate.W (2*k+1):ℝ) := by
  have h := GHZBallTransfer.ball_probability (2*k+1)
  rw [odd_ball_probability] at h
  have H := (le_div_iff₀ (show 0<(4:ℝ)^(2*k+1) by positivity)).mp h
  rw [←scaled_tail]
  linarith only [H]

private theorem four_le (f : ℕ → ℕ) :
    f 138 + f 139 + f 140 + f 141 ≤ ∑ j ∈ Finset.Ico 138 277, f j := by
  have h : Finset.Ico 138 142 ⊆ Finset.Ico 138 277 :=
    Finset.Ico_subset_Ico_right (by decide)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=f) h (fun _ _ _ => Nat.zero_le _))
  rw [show Finset.Ico 138 142 = {138,139,140,141} by decide]
  simp [add_assoc]

private theorem firstFour_le : GHZBall.firstFour ≤ numerator 138 := by
  apply four_le (fun j => Nat.choose 277 (j+1)*3^(277-(j+1)))

theorem finite_separation : (2+Real.sqrt 2)^277 < (GHZRate.W 277:ℝ) := by
  calc
    _ < 4*(GHZBall.firstFour:ℝ)/9 := GHZBall.four_terms_separate
    _ ≤ (4/9:ℝ)*(numerator 138:ℝ) := by
      have h : (GHZBall.firstFour:ℝ) ≤ numerator 138 := by exact_mod_cast firstFour_le
      linarith
    _ ≤ _ := odd_wins 138

theorem optimal_nonquadratic (t : Strategy 277) (h : (wins t).card=GHZRate.W 277) :
    ¬ Quadratic t.f ∧ ¬ Quadratic t.g ∧ ¬ Quadratic t.h := by
  have excluded : ¬(Quadratic t.f ∨ Quadratic t.g ∨ Quadratic t.h) := by
    intro q
    have H := quadratic_probability t q
    rw [h,GHZAffineCover.base,div_pow] at H
    exact (not_le_of_gt finite_separation) ((div_le_div_iff_of_pos_right (by positivity)).mp H)
  exact ⟨fun a => excluded (.inl a),fun b => excluded (.inr (.inl b)),fun c => excluded (.inr (.inr c))⟩

end
end SumDifference.GHZBallPaper
