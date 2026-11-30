/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import SumDifference.FiniteSetLaw

noncomputable section
open scoped Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.Homogenization

theorem ordinary_box_log_bound (R : Finset ℚ)
    (hR : ValidSlopeSystem (R.image (fun r : ℚ => (r : Slope))) ⊤)
    (β : ℝ) (hb : OrdinaryAdmissible (R.image (fun r : ℚ => (r : Slope))) ⊤ β)
    (G S : Finset (ℤ × ℤ)) (hG : G.Nonempty) (hS : S.Nonempty)
    (p m : ℕ) (hp : 0 < p) (hm : 0 < m) (δ K M : ℝ) (hK : 0 < K)
    (hout : (m : ℝ)/(1280*(p : ℝ)^δ) ≤ ((S.image Prod.snd).card : ℝ))
    (hrows : ∀ r ∈ R, ((S.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card : ℝ) ≤
      K*(m : ℝ)*(p : ℝ)^(δ-1)*
        ((G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card : ℝ))
    (hinputs : ∀ r ∈ R,
      Real.log ((G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card : ℝ) ≤ M) :
    Real.log (m : ℝ)-δ*Real.log (p : ℝ)-Real.log 1280 ≤
      β*(Real.log (m : ℝ)+(δ-1)*Real.log (p : ℝ)+M+Real.log K) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlower : Real.log (m : ℝ)-δ*Real.log (p : ℝ)-Real.log 1280 ≤
      Real.log ((S.image Prod.snd).card : ℝ) := by
    have harg : (0 : ℝ) < (m : ℝ)/(1280*(p : ℝ)^δ) := by positivity
    have h := Real.log_le_log harg hout
    rw [Real.log_div hmR.ne' (by positivity),
      Real.log_mul (by norm_num : (1280 : ℝ) ≠ 0) (by positivity),
      Real.log_rpow hpR] at h
    linarith
  apply hlower.trans
  apply ordinary_integer_set_bound R hR β hb S hS
  intro r hr
  have hSpos : (0 : ℝ) <
      (S.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card := by
    exact_mod_cast Finset.card_pos.mpr (hS.image _)
  have hGpos : (0 : ℝ) <
      (G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card := by
    exact_mod_cast Finset.card_pos.mpr (hG.image _)
  have h := Real.log_le_log hSpos (hrows r hr)
  rw [Real.log_mul (by positivity) hGpos.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_mul hK.ne' hmR.ne',Real.log_rpow hpR] at h
  linarith [hinputs r hr]

end SumDifference.Homogenization
