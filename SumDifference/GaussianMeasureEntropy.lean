/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianClassification

/-! Differential entropy of probability laws, defined using their Radon–Nikodym
 derivative. All Gaussian integrands below are proved integrable. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SumDifference.GaussianEntropy

/-- Differential entropy relative to the specified reference measure. -/
def measureEntropy {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  densityEntropy (fun x => (μ.rnDeriv ν x).toReal) ν

def entropyIntegrable {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : Prop :=
  Integrable (fun x => Real.negMulLog ((μ.rnDeriv ν x).toReal)) ν

theorem measureEntropy_withDensity {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] (f : α → ℝ) (hf : Measurable f)
    (hpos : ∀ x, 0 ≤ f x) :
    measureEntropy (ν.withDensity (fun x => ENNReal.ofReal (f x))) ν = densityEntropy f ν := by
  unfold measureEntropy densityEntropy
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity ν hf.ennreal_ofReal] with x hx
  rw [hx,ENNReal.toReal_ofReal (hpos x)]

theorem entropyIntegrable_withDensity {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] (f : α → ℝ) (hf : Measurable f)
    (hpos : ∀ x, 0 ≤ f x) (hi : Integrable (fun x => Real.negMulLog (f x)) ν) :
    entropyIntegrable (ν.withDensity (fun x => ENNReal.ofReal (f x))) ν := by
  apply hi.congr
  filter_upwards [Measure.rnDeriv_withDensity ν hf.ennreal_ofReal] with x hx
  rw [hx,ENNReal.toReal_ofReal (hpos x)]

theorem covariance_density_measurable (S : SumDifference.Covariance) :
    Measurable (covarianceDensity S) := by
  exact ((measurable_gaussianPDFReal 0 (firstVariance S)).comp
    (measurable_fst.comp (shear (S.z/S.x)).measurable)).mul
      ((measurable_gaussianPDFReal 0 (conditionalVariance S)).comp
        (measurable_snd.comp (shear (S.z/S.x)).measurable))

theorem mean_density_measurable (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    Measurable (meanDensity S m) :=
  (covariance_density_measurable S).comp (measurable_id.sub measurable_const)

theorem mean_entropy_integrable (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    Integrable (fun z => Real.negMulLog (meanDensity S m z)) (volume.prod volume) := by
  exact (((translation_preserves_volume m).symm (MeasurableEquiv.addRight m)).integrable_comp_emb
    (MeasurableEquiv.addRight m).symm.measurableEmbedding).mpr (covariance_entropy_integrable S)

theorem gaussian_measure_entropy (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    measureEntropy (gaussianReal μ v) volume =
      (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*(v : ℝ)) := by
  rw [gaussianReal_of_var_ne_zero μ hv]
  change measureEntropy (volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal μ v x))) volume = _
  rw [measureEntropy_withDensity _ _ (measurable_gaussianPDFReal μ v)
    (gaussianPDFReal_nonneg μ v)]
  exact gaussian_density_entropy μ v hv

theorem gaussian_measure_entropy_integrable (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    entropyIntegrable (gaussianReal μ v) volume := by
  rw [gaussianReal_of_var_ne_zero μ hv]
  exact entropyIntegrable_withDensity _ _ (measurable_gaussianPDFReal μ v)
    (gaussianPDFReal_nonneg μ v) (gaussian_entropy_integrable μ v hv)

theorem mean_measure_entropy (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    measureEntropy (meanLaw S m) (volume.prod volume) =
      Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log S.det := by
  rw [meanLaw_density,measureEntropy_withDensity _ _ (mean_density_measurable S m)
    (fun z => (covariance_density_pos S (z-m)).le)]
  exact mean_density_entropy S m

theorem mean_measure_entropy_integrable (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    entropyIntegrable (meanLaw S m) (volume.prod volume) := by
  rw [meanLaw_density]
  exact entropyIntegrable_withDensity _ _ (mean_density_measurable S m)
    (fun z => (covariance_density_pos S (z-m)).le) (mean_entropy_integrable S m)

/-- Joint entropy formula for every nondegenerate Gaussian measure. -/
theorem nondegenerate_joint_entropy (G : NondegenerateGaussianPair) :
    measureEntropy G.law (volume.prod volume) =
      Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log G.covariance.det := by
  rw [nondegenerate_representation]
  exact mean_measure_entropy _ _

theorem nondegenerate_joint_entropy_integrable (G : NondegenerateGaussianPair) :
    entropyIntegrable G.law (volume.prod volume) := by
  rw [nondegenerate_representation]
  exact mean_measure_entropy_integrable _ _

/-- Projection entropy formula with arbitrary real row and arbitrary means. -/
theorem nondegenerate_projection_entropy (G : NondegenerateGaussianPair) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) :
    measureEntropy (G.law.map (rowMap a b)) volume =
      (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log (G.covariance.variance a b) := by
  rw [nondegenerate_projection,gaussian_measure_entropy _ _ (projectionVariance_ne_zero _ h)]
  change (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*G.covariance.variance a b) = _
  rw [Real.log_mul (by positivity : 2*Real.pi*Real.exp 1 ≠ 0) (G.covariance.variance_pos h).ne']
  ring

theorem nondegenerate_projection_entropy_integrable (G : NondegenerateGaussianPair) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) : entropyIntegrable (G.law.map (rowMap a b)) volume := by
  rw [nondegenerate_projection]
  exact gaussian_measure_entropy_integrable _ _ (projectionVariance_ne_zero _ h)

end SumDifference.GaussianEntropy
