/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace SumDifference.LogCertificates

theorem log_2_bounds : (6931471805599453094172320031/10000000000000000000000000000 : ℝ) ≤ Real.log (2 : ℝ) ∧
    Real.log (2 : ℝ) ≤ (3465735902799726547086161177/5000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (1/3 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  constructor <;> linarith

theorem log_3_bounds : (2197224577336219382790490237/2000000000000000000000000000 : ℝ) ≤ Real.log (3 : ℝ) ∧
    Real.log (3 : ℝ) ≤ (10986122886681096913952453509/10000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (1/5 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (3 : ℝ) = Real.log (3/2 : ℝ) + 1*Real.log (2 : ℝ) := by
    have hid : (3 : ℝ) = (3/2 : ℝ) * (2 : ℝ)^1 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_5_bounds : (3218875824868200749201518193/2000000000000000000000000000 : ℝ) ≤ Real.log (5 : ℝ) ∧
    Real.log (5 : ℝ) ≤ (4023594781085250936501898903/2500000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (1/9 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (5 : ℝ) = Real.log (5/4 : ℝ) + 2*Real.log (2 : ℝ) := by
    have hid : (5 : ℝ) = (5/4 : ℝ) * (2 : ℝ)^2 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_13_bounds : (1603093348413460460033429429/625000000000000000000000000 : ℝ) ≤ Real.log (13 : ℝ) ∧
    Real.log (13 : ℝ) ≤ (12824746787307683680267438917/5000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (5/21 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (13 : ℝ) = Real.log (13/8 : ℝ) + 3*Real.log (2 : ℝ) := by
    have hid : (13 : ℝ) = (13/8 : ℝ) * (2 : ℝ)^3 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_17_bounds : (7083033360140540200623835361/2500000000000000000000000000 : ℝ) ≤ Real.log (17 : ℝ) ∧
    Real.log (17 : ℝ) ≤ (28332133440562160802495350737/10000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (1/33 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (17 : ℝ) = Real.log (17/16 : ℝ) + 4*Real.log (2 : ℝ) := by
    have hid : (17 : ℝ) = (17/16 : ℝ) * (2 : ℝ)^4 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_61_bounds : (20554369320866556243756942541/5000000000000000000000000000 : ℝ) ≤ Real.log (61 : ℝ) ∧
    Real.log (61 : ℝ) ≤ (8221747728346622497502779353/2000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (29/93 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (61 : ℝ) = Real.log (61/32 : ℝ) + 5*Real.log (2 : ℝ) := by
    have hid : (61 : ℝ) = (61/32 : ℝ) * (2 : ℝ)^5 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_109_bounds : (2345673941114571850188657871/500000000000000000000000000 : ℝ) ≤ Real.log (109 : ℝ) ∧
    Real.log (109 : ℝ) ≤ (46913478822291437003773171359/10000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (45/173 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (109 : ℝ) = Real.log (109/64 : ℝ) + 6*Real.log (2 : ℝ) := by
    have hid : (109 : ℝ) = (109/64 : ℝ) * (2 : ℝ)^6 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_197_bounds : (26416018643689942533898982503/5000000000000000000000000000 : ℝ) ≤ Real.log (197 : ℝ) ∧
    Real.log (197 : ℝ) ≤ (13208009321844971266949495317/2500000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (69/325 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (197 : ℝ) = Real.log (197/128 : ℝ) + 7*Real.log (2 : ℝ) := by
    have hid : (197 : ℝ) = (197/128 : ℝ) * (2 : ℝ)^7 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_69761_bounds : (892226431467400272325446643/80000000000000000000000000 : ℝ) ≤ Real.log (69761 : ℝ) ∧
    Real.log (69761 : ℝ) ≤ (13941037991678129255085108443/1250000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (4225/135297 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (69761 : ℝ) = Real.log (69761/65536 : ℝ) + 16*Real.log (2 : ℝ) := by
    have hid : (69761 : ℝ) = (69761/65536 : ℝ) * (2 : ℝ)^16 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

theorem log_171491_bounds : (24104572132153990829755036359/2000000000000000000000000000 : ℝ) ≤ Real.log (171491 : ℝ) ∧
    Real.log (171491 : ℝ) ≤ (120522860660769954148775221287/10000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le (x := (40419/302563 : ℝ)) (by norm_num) 26
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have he : Real.log (171491 : ℝ) = Real.log (171491/131072 : ℝ) + 17*Real.log (2 : ℝ) := by
    have hid : (171491 : ℝ) = (171491/131072 : ℝ) * (2 : ℝ)^17 := by norm_num
    rw [hid,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have htwo := log_2_bounds
  constructor <;> linarith

end SumDifference.LogCertificates
