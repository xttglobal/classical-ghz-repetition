/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZBallGeometry
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Explicit finite-dimensional estimates for the ball probability. -/

namespace SumDifference.GHZBallGeometry

open Set Metric MeasureTheory
open scoped Real

theorem profile_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ profile n t := by
  have h := abs_le.mpr ht
  exact Real.rpow_nonneg (by nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr h), sq_abs t]) _

theorem integral_t_mul_profile (n : ℕ) :
    (∫ t in (1/2 : ℝ)..1, t * profile n t) = (3/4 : ℝ) ^ ((n : ℝ)/2 + 1) / ((n : ℝ)+2) := by
  let F : ℝ → ℝ := fun t => -((1 - t ^ 2) ^ ((n : ℝ)/2 + 1)) / ((n : ℝ)+2)
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hF (t : ℝ) : HasDerivAt F (t * profile n t) t := by
    have h0 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_id t).fun_pow 2 |>.const_sub (1 : ℝ)
    have he : 1 ≤ (n : ℝ)/2 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := h0.rpow_const (Or.inr he)
    refine (h1.neg.div_const ((n : ℝ)+2)).congr_deriv ?_
    unfold profile
    rw [show (n : ℝ)/2 + 1 - 1 = (n : ℝ)/2 by ring]
    field_simp [hn.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((continuous_id.mul (continuous_profile n)).intervalIntegrable _ _)]
  dsimp only [F]
  rw [show (1 : ℝ) - 1 ^ 2 = 0 by norm_num,
    Real.zero_rpow (by positivity : (n : ℝ)/2 + 1 ≠ 0)]
  norm_num [neg_div]

theorem capIntegral_lower (n : ℕ) :
    (3/4 : ℝ) ^ ((n : ℝ)/2 + 1) / ((n : ℝ)+2) ≤
      ∫ t in (1/2 : ℝ)..1, profile n t := by
  rw [← integral_t_mul_profile]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_id.mul (continuous_profile n)).intervalIntegrable _ _)
    ((continuous_profile n).intervalIntegrable _ _) ?_
  intro t ht
  exact mul_le_of_le_one_left (profile_nonneg n ⟨by linarith [ht.1], ht.2⟩) ht.2

private theorem unitVolume_eq_gamma (n : ℕ) :
    unitVolume n = (√Real.pi)^n / Real.Gamma ((n : ℝ)/2 + 1) := by
  cases n with
  | zero => simp [unitVolume_zero, Real.Gamma_one]
  | succ n =>
    rw [unitVolume, unitBall, EuclideanSpace.volume_closedBall]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    apply ENNReal.toReal_ofReal
    exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le

private theorem gamma_midpoint_upper {z : ℝ} (hz : 0 < z) :
    Real.Gamma (z + 1/2) ≤ √z * Real.Gamma z := by
  obtain ⟨_, hconv⟩ := Real.convexOn_log_Gamma
  have h := @hconv z hz (z + 1) (by change 0 < z + 1; positivity)
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, Function.comp_apply] at h
  rw [show (1/2 : ℝ)*z + (1/2)*(z+1) = z + 1/2 by ring, Real.Gamma_add_one hz.ne',
    Real.log_mul hz.ne' (Real.Gamma_pos_of_pos hz).ne'] at h
  have hs : 0 < √z := Real.sqrt_pos.2 hz
  apply (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos hs (Real.Gamma_pos_of_pos hz))).1
  rw [Real.log_mul hs.ne' (Real.Gamma_pos_of_pos hz).ne', Real.log_sqrt hz.le]
  linarith

theorem volume_ratio_lower (n : ℕ) :
    3 / √(2 * Real.pi * ((n : ℝ)+3)) ≤
      3 * (unitVolume n / unitVolume (n+1)) / ((n : ℝ)+2) := by
  let z := (n : ℝ)/2 + 3/2
  have hz : 0 < z := by dsimp [z]; positivity
  have hg := Real.Gamma_pos_of_pos hz
  have hg' : 0 < Real.Gamma (z + 1/2) := Real.Gamma_pos_of_pos (by positivity)
  have hg₀ : 0 < Real.Gamma ((n : ℝ)/2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < √Real.pi := by positivity
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hratio : unitVolume n / unitVolume (n+1) =
      Real.Gamma z / (√Real.pi * Real.Gamma ((n : ℝ)/2 + 1)) := by
    rw [unitVolume_eq_gamma, unitVolume_eq_gamma, Nat.cast_add, Nat.cast_one, pow_succ,
      show ((n : ℝ) + 1)/2 + 1 = z by dsimp [z]; ring]
    field_simp [hg.ne', hg₀.ne', hπ.ne', pow_ne_zero _ hπ.ne']
  have hgAdd : Real.Gamma (z + 1/2) = ((n : ℝ)/2 + 1) * Real.Gamma ((n : ℝ)/2 + 1) := by
    rw [show z + 1/2 = ((n : ℝ)/2 + 1) + 1 by dsimp [z]; ring]
    exact Real.Gamma_add_one (by positivity)
  have hsqrt : √(2 * Real.pi * ((n : ℝ)+3)) = 2 * √Real.pi * √z := by
    rw [show 2 * Real.pi * ((n : ℝ)+3) = 4 * Real.pi * z by dsimp [z]; ring,
      Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hratio, hsqrt]
  have hbound : 3 / (2 * √Real.pi * √z) ≤
      3 * Real.Gamma z / (2 * √Real.pi * Real.Gamma (z + 1/2)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith [mul_le_mul_of_nonneg_left (gamma_midpoint_upper hz)
      (by positivity : (0 : ℝ) ≤ 3 * (2 * √Real.pi))]
  refine hbound.trans_eq ?_
  rw [hgAdd]
  field_simp [hπ.ne', hg₀.ne', hden.ne']

/-- Explicit lower bound for the success probability in dimension `n + 1`. -/
theorem successProbability_succ_lower (n : ℕ) :
    3 / √(2 * Real.pi * ((n : ℝ)+3)) * (3/4 : ℝ) ^ ((n : ℝ)/2 + 1) ≤
      successProbability (n + 1) := by
  rw [successProbability_succ]
  have hJ := mul_le_mul_of_nonneg_left (capIntegral_lower n)
    (show 0 ≤ 3 * (unitVolume n / unitVolume (n+1)) by
      positivity [unitVolume_pos n, unitVolume_pos (n+1)])
  refine le_trans ?_ hJ
  rw [show 3 * (unitVolume n / unitVolume (n+1)) *
        ((3/4 : ℝ) ^ ((n : ℝ)/2 + 1) / ((n : ℝ)+2)) =
      (3 * (unitVolume n / unitVolume (n+1)) / ((n : ℝ)+2)) *
        (3/4 : ℝ) ^ ((n : ℝ)/2 + 1) by ring]
  exact mul_le_mul_of_nonneg_right (volume_ratio_lower n) (by positivity)

theorem successProbability_one : successProbability 1 = 3/4 := by
  have h : unitVolume (0 + 1) = 2 := by
    rw [unitVolume_succ_eq_integral, unitVolume_zero]
    norm_num [profile, intervalIntegral.integral_const]
  change successProbability (0+1) = 3/4
  rw [successProbability_succ, h, unitVolume_zero]
  norm_num [profile, intervalIntegral.integral_const]

theorem scaled_constant (n : ℕ) :
    2 * √(3 : ℝ) / (9 * √(2 * Real.pi * ((n : ℝ)+3))) * (√(3 : ℝ)/2)^(n+1) =
      (4/27:ℝ)*(3/√(2*Real.pi*((n:ℝ)+3))*(3/4:ℝ)^((n:ℝ)/2+1)) := by
  have hpow : (3/4 : ℝ) ^ ((n : ℝ)/2 + 1) = (√(3 : ℝ) / 2) ^ (n+1) * (√(3 : ℝ) / 2) := by
    have hbase : √(3/4 : ℝ) = √(3 : ℝ)/2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [← hbase, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3/4),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3/4)]
    congr 1
    push_cast
    ring
  rw [hpow]; ring

/-- The explicit finite-length bound with the hash factor included. -/
theorem successProbability_scaled_lower (n : ℕ) :
    2 * √(3 : ℝ) / (9 * √(2 * Real.pi * ((n : ℝ)+3))) *
        (√(3 : ℝ) / 2) ^ (n+1) ≤
      (4/27 : ℝ) * successProbability (n+1) := by
  rw [scaled_constant]
  exact mul_le_mul_of_nonneg_left (successProbability_succ_lower n) (by norm_num)

end SumDifference.GHZBallGeometry
