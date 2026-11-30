/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianCutoffs

/-! The density of the first marginal is the fiber integral. -/
noncomputable section
open MeasureTheory
namespace SumDifference.GaussianEntropy

/-- Exact marginal law. -/
theorem map_fst_withDensity_real (f : ℝ×ℝ → ℝ) (hm : Measurable f)
    (hp : ∀ z, 0 ≤ f z) (hi : ∀ t, Integrable (fun q => f (t,q)) volume) :
    ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map Prod.fst =
      volume.withDensity (fun t => ENNReal.ofReal (∫ q, f (t,q) ∂volume)) := by
  have hmarg : Measurable (fun t => ∫ q, f (t,q) ∂volume) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  apply Measure.ext_of_lintegral
  intro φ hφ
  have hφfst : Measurable (fun z : ℝ×ℝ => φ z.1) := hφ.comp measurable_fst
  rw [lintegral_map hφ measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hφfst,
    lintegral_withDensity_eq_lintegral_mul _ hmarg.ennreal_ofReal hφ]
  simp only [Pi.mul_apply]
  have htotal : AEMeasurable (fun z : ℝ×ℝ => ENNReal.ofReal (f z)*φ z.1) (volume.prod volume) :=
    ((hm.ennreal_ofReal).mul hφfst).aemeasurable
  rw [lintegral_prod _ htotal]
  apply lintegral_congr
  intro t
  change (∫⁻ q, ENNReal.ofReal (f (t,q))*φ t ∂volume) =
    ENNReal.ofReal (∫ q, f (t,q) ∂volume)*φ t
  have hslice : Measurable (fun q : ℝ => f (t,q)) := hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hslice.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (hi t) (Filter.Eventually.of_forall (fun q => hp (t,q)))]

end SumDifference.GaussianEntropy
