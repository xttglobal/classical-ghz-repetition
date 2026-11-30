/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianCutoffs
import SumDifference.LatticeTransport

/-! Exact covariance and density transport under a unimodular coordinate map.
This gives the fiber Gaussian density used in projected cutoff convergence. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SumDifference.GaussianEntropy
open SumDifference.LatticeTransport

def coordinateCross (S : SumDifference.Covariance) (a b c d : ℝ) : ℝ :=
  a*c*S.x+(a*d+b*c)*S.z+b*d*S.y

theorem coordinate_covariance_det (S : SumDifference.Covariance) (a b c d : ℝ) :
    S.variance b a*S.variance d c-(coordinateCross S a b c d)^2 =
      (a*d-b*c)^2*S.det := by
  unfold SumDifference.Covariance.variance SumDifference.Covariance.det coordinateCross
  ring

def coordinateCovariance (S : SumDifference.Covariance) (a b c d : ℝ)
    (h : a*d-b*c = 1) : SumDifference.Covariance where
  x := S.variance b a
  y := S.variance d c
  z := coordinateCross S a b c d
  x_pos := by
    apply S.variance_pos
    by_contra hh
    push Not at hh
    simp [hh.1,hh.2] at h
  det_pos := by
    rw [coordinate_covariance_det,h,one_pow,one_mul]
    exact S.det_pos

@[simp] theorem coordinateCovariance_det (S : SumDifference.Covariance) (a b c d : ℝ) (h) :
    (coordinateCovariance S a b c d h).det = S.det := by
  change S.variance b a*S.variance d c-(coordinateCross S a b c d)^2 = _
  rw [coordinate_covariance_det,h,one_pow,one_mul]

theorem coordinateCovariance_variance (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (α β : ℝ) :
    (coordinateCovariance S a b c d h).variance α β =
      S.variance (β*b+α*d) (β*a+α*c) := by
  unfold coordinateCovariance SumDifference.Covariance.variance coordinateCross
  ring

theorem coordinateCovariance_projectionVariance (S : SumDifference.Covariance)
    (a b c d : ℝ) (h) (α β : ℝ) :
    projectionVariance (coordinateCovariance S a b c d h) α β =
      projectionVariance S (β*b+α*d) (β*a+α*c) := by
  apply NNReal.coe_injective
  exact coordinateCovariance_variance S a b c d h α β

/-- The image law of the Gaussian density has the transformed covariance. -/
theorem covarianceLaw_coordinate_image (S : SumDifference.Covariance) (a b c d : ℝ) (h) :
    (covarianceLaw S).map (coordinateMeasurableEquiv a b c d h) =
      covarianceLaw (coordinateCovariance S a b c d h) := by
  let e := coordinateMeasurableEquiv a b c d h
  haveI : IsProbabilityMeasure ((covarianceLaw S).map e) :=
    Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,dual_as_row L]
  have hproj : (covarianceLaw (coordinateCovariance S a b c d h)).map
      (rowMap (L (0,1)) (L (1,0))) =
      gaussianReal 0 (projectionVariance (coordinateCovariance S a b c d h) (L (0,1)) (L (1,0))) :=
    covariance_projection _ _ _
  rw [hproj,Measure.map_map (by fun_prop) e.measurable]
  have he : ((rowMap (L (0,1)) (L (1,0))) ∘ e) =
      (fun z : ℝ×ℝ => (L (1,0)*a+L (0,1)*c)*z.1+(L (1,0)*b+L (0,1)*d)*z.2) := by
    funext z
    simp only [Function.comp_apply,rowMap_apply,e,coordinateMeasurableEquiv_apply]
    ring
  rw [he,covariance_projection,coordinateCovariance_projectionVariance]

/-- Equality of transported Gaussian densities at every point. -/
theorem covarianceDensity_coordinate (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (z : ℝ×ℝ) :
    covarianceDensity S ((coordinateMeasurableEquiv a b c d h).symm z) =
      covarianceDensity (coordinateCovariance S a b c d h) z := by
  let e := coordinateMeasurableEquiv a b c d h
  have he := coordinateMeasurableEquiv_preserves_volume a b c d h
  have hl := covarianceLaw_coordinate_image S a b c d h
  have hm := density_map_symm (volume.prod volume) e.symm (he.symm e)
    (fun z => ENNReal.ofReal (covarianceDensity S z))
  simp only [MeasurableEquiv.symm_symm] at hm
  rw [covarianceLaw] at hl
  change ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (covarianceDensity S z))).map e =
    covarianceLaw (coordinateCovariance S a b c d h) at hl
  rw [hm] at hl
  change (volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (covarianceDensity S (e.symm z))) =
    (volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (covarianceDensity (coordinateCovariance S a b c d h) z)) at hl
  have hae : (fun z => covarianceDensity S (e.symm z)) =ᵐ[volume.prod volume]
      covarianceDensity (coordinateCovariance S a b c d h) := by
    have hf := (withDensity_eq_iff_of_sigmaFinite
      (((covariance_density_measurable S).comp e.symm.measurable).ennreal_ofReal.aemeasurable)
      ((covariance_density_measurable _).ennreal_ofReal.aemeasurable)).mp hl
    filter_upwards [hf] with z hz
    have hh := congrArg ENNReal.toReal hz
    simpa only [Function.comp_apply,ENNReal.toReal_ofReal (covariance_density_pos S (e.symm z)).le,
      ENNReal.toReal_ofReal (covariance_density_pos _ z).le] using hh
  have hcont : Continuous (fun z => covarianceDensity S (e.symm z)) :=
    (covariance_density_smooth S).continuous.comp
      (coordinateEquiv a b c d h).toContinuousLinearEquiv.symm.continuous
  exact congrFun ((Continuous.ae_eq_iff_eq (volume.prod volume) hcont
    (covariance_density_smooth _).continuous).mp hae) z

theorem covariance_fiber_integrable (S : SumDifference.Covariance) (t : ℝ) :
    Integrable (fun q => covarianceDensity S (t,q)) volume := by
  change Integrable (fun q => gaussianPDFReal 0 (firstVariance S) t*
    gaussianPDFReal 0 (conditionalVariance S) (q-(S.z/S.x)*t)) volume
  have he (q : ℝ) : gaussianPDFReal 0 (conditionalVariance S) (q-(S.z/S.x)*t) =
      gaussianPDFReal ((S.z/S.x)*t) (conditionalVariance S) q := by
    simp only [gaussianPDFReal,sub_zero]
  simp_rw [he]
  exact (integrable_gaussianPDFReal _ _).const_mul _

theorem covariance_fiber_mass (S : SumDifference.Covariance) (t : ℝ) :
    ∫ q, covarianceDensity S (t,q) ∂volume = gaussianPDFReal 0 (firstVariance S) t := by
  change (∫ q, gaussianPDFReal 0 (firstVariance S) t*
    gaussianPDFReal 0 (conditionalVariance S) (q-(S.z/S.x)*t) ∂volume) = _
  rw [integral_const_mul,integral_sub_right_eq_self,
    integral_gaussianPDFReal_eq_one _ (conditionalVariance_ne_zero S),mul_one]

end SumDifference.GaussianEntropy
