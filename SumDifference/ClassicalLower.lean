/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.RationalLower
import SumDifference.LogCertificates

noncomputable section
open scoped Classical
open Foundations.Entropy Foundations.Entropy.RationalGL2
open SumDifference.GaussianEntropy Entropy
namespace SumDifference.GaussianLower

theorem gaussianThreshold_classical : gaussianThreshold (-1) 1 = Real.log 12/Real.log 4 := by
  norm_num [gaussianThreshold,hexagonalForm]
  rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
    show (12 : ℝ) = 3*4 by norm_num,Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (by norm_num : (4 : ℝ) ≠ 0)]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 4))]
  <;> ring

theorem classical_ordinary_SD_lower
    (hvalid : ValidSlopeSystem standardInputs ((-1 : ℚ) : Slope)) :
    Real.log 12/Real.log 4 ≤ SD standardInputs ((-1 : ℚ) : Slope) hvalid := by
  have h := ordinary_SD_gaussian_lower (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [gaussianThreshold_classical,SD] using h

theorem classical_constant_decimal :
    (17924812503605780907/10000000000000000000 : ℝ) < Real.log 12/Real.log 4 ∧
    Real.log 12/Real.log 4 < (17924812503605780908/10000000000000000000 : ℝ) := by
  have hd : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have he4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have he12 : Real.log (12 : ℝ) = Real.log 3+2*Real.log 2 := by
    rw [show (12 : ℝ) = 3*4 by norm_num,Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (by norm_num : (4 : ℝ) ≠ 0),he4]
  constructor
  · apply (lt_div_iff₀ hd).mpr
    rw [he4,he12]
    linarith [SumDifference.LogCertificates.log_2_bounds,SumDifference.LogCertificates.log_3_bounds]
  · apply (div_lt_iff₀ hd).mpr
    rw [he4,he12]
    linarith [SumDifference.LogCertificates.log_2_bounds,SumDifference.LogCertificates.log_3_bounds]

theorem gaussianThreshold_mono_Q {a b c d : ℝ}
    (hab : 0 < hexagonalForm a b) (hcd : 0 < hexagonalForm c d)
    (hden : 0 < Real.log ((4/3 : ℝ)*hexagonalForm a b))
    (hle : hexagonalForm a b ≤ hexagonalForm c d) :
    gaussianThreshold a b ≤ gaussianThreshold c d := by
  have hlog : Real.log ((4/3 : ℝ)*hexagonalForm a b) ≤
      Real.log ((4/3 : ℝ)*hexagonalForm c d) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hle (by norm_num))
  have hquot := div_le_div_of_nonneg_left (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 4/3))) hden hlog
  unfold gaussianThreshold
  linarith

theorem classical_le_gaussianThreshold {a b : ℝ} (hQ : 3 ≤ hexagonalForm a b) :
    Real.log 12/Real.log 4 ≤ gaussianThreshold a b := by
  rw [← gaussianThreshold_classical]
  apply gaussianThreshold_mono_Q (by norm_num [hexagonalForm]) (by linarith)
    (by norm_num [hexagonalForm]; exact Real.log_pos (by norm_num))
  norm_num [hexagonalForm]
  exact hQ

end SumDifference.GaussianLower
