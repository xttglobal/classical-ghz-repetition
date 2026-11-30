/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianProjections

/-! Means, covariance moments, and classification of Gaussian measures
on the real plane. Positivity refers to their covariance moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SumDifference.GaussianEntropy

def rowMap (a b : ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  b • ContinuousLinearMap.fst ℝ ℝ ℝ+a • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem rowMap_apply (a b : ℝ) (z : ℝ×ℝ) : rowMap a b z = b*z.1+a*z.2 := rfl

theorem dual_as_row (L : (ℝ×ℝ) →L[ℝ] ℝ) :
    L = rowMap (L (0,1)) (L (1,0)) := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.1 • ((1,0) : ℝ×ℝ)+z.2 • ((0,1) : ℝ×ℝ) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add,map_smul,rowMap_apply,smul_eq_mul]
  ring

instance covarianceLaw_gaussian (S : SumDifference.Covariance) : IsGaussian (covarianceLaw S) := by
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  rw [dual_as_row L]
  exact ⟨0,projectionVariance S (L (0,1)) (L (1,0)),covariance_projection S _ _⟩

theorem translation_preserves_volume (m : ℝ×ℝ) :
    MeasurePreserving (MeasurableEquiv.addRight m) (volume.prod volume) (volume.prod volume) :=
  ⟨(MeasurableEquiv.addRight m).measurable,map_add_right_eq_self (volume.prod volume) m⟩

def meanDensity (S : SumDifference.Covariance) (m z : ℝ×ℝ) : ℝ :=
  covarianceDensity S (z-m)

def meanLaw (S : SumDifference.Covariance) (m : ℝ×ℝ) : Measure (ℝ×ℝ) :=
  (covarianceLaw S).map (MeasurableEquiv.addRight m)

theorem meanLaw_density (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    meanLaw S m = (volume.prod volume).withDensity (fun z => ENNReal.ofReal (meanDensity S m z)) := by
  unfold meanLaw covarianceLaw
  have hh := density_map_symm (volume.prod volume) (MeasurableEquiv.addRight m).symm
    ((translation_preserves_volume m).symm _) (fun z => ENNReal.ofReal (covarianceDensity S z))
  simpa only [MeasurableEquiv.symm_symm,meanDensity, MeasurableEquiv.coe_addRight,
    MeasurableEquiv.symm_addRight, sub_eq_add_neg, neg_neg] using hh

instance meanLaw_probability (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    IsProbabilityMeasure (meanLaw S m) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.addRight m).measurable.aemeasurable

theorem mean_projection (S : SumDifference.Covariance) (m : ℝ×ℝ) (a b : ℝ) :
    (meanLaw S m).map (rowMap a b) =
      gaussianReal (b*m.1+a*m.2) (projectionVariance S a b) := by
  unfold meanLaw
  rw [Measure.map_map (by fun_prop) (MeasurableEquiv.addRight m).measurable]
  have he : ((rowMap a b) ∘ (MeasurableEquiv.addRight m)) =
      (fun x : ℝ => x+(b*m.1+a*m.2)) ∘ (rowMap a b) := by
    funext z
    change b*(z.1+m.1)+a*(z.2+m.2) = b*z.1+a*z.2+(b*m.1+a*m.2)
    ring
  have hproj : (covarianceLaw S).map (rowMap a b) =
      gaussianReal 0 (projectionVariance S a b) := covariance_projection S a b
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),hproj,
    gaussianReal_map_add_const]
  simp

instance meanLaw_gaussian (S : SumDifference.Covariance) (m : ℝ×ℝ) : IsGaussian (meanLaw S m) := by
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  rw [dual_as_row L]
  exact ⟨_,_,mean_projection S m _ _⟩

theorem mean_density_entropy (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    densityEntropy (meanDensity S m) (volume.prod volume) =
      Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log S.det := by
  have hh := ((translation_preserves_volume m).symm (MeasurableEquiv.addRight m)).integral_comp'
    (fun z => Real.negMulLog (covarianceDensity S z))
  exact hh.trans (covariance_density_entropy S)

def firstMean (μ : Measure (ℝ×ℝ)) : ℝ := ∫ z, z.1 ∂μ
def secondMean (μ : Measure (ℝ×ℝ)) : ℝ := ∫ z, z.2 ∂μ
def firstMomentVariance (μ : Measure (ℝ×ℝ)) : ℝ := variance Prod.fst μ
def secondMomentVariance (μ : Measure (ℝ×ℝ)) : ℝ := variance Prod.snd μ
def crossMomentCovariance (μ : Measure (ℝ×ℝ)) : ℝ := covariance Prod.fst Prod.snd μ

theorem gaussian_first_memLp (μ : Measure (ℝ×ℝ)) [IsGaussian μ] : MemLp Prod.fst 2 μ :=
  IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by norm_num)
theorem gaussian_second_memLp (μ : Measure (ℝ×ℝ)) [IsGaussian μ] : MemLp Prod.snd 2 μ :=
  IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by norm_num)

theorem row_mean (μ : Measure (ℝ×ℝ)) [IsGaussian μ] (a b : ℝ) :
    ∫ z, rowMap a b z ∂μ = b*firstMean μ+a*secondMean μ := by
  simp_rw [rowMap_apply]
  have hf : Integrable (fun z : ℝ×ℝ => b*z.1) μ :=
    (IsGaussian.integrable_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ)).const_mul b
  have hs : Integrable (fun z : ℝ×ℝ => a*z.2) μ :=
    (IsGaussian.integrable_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ)).const_mul a
  rw [integral_add hf hs,
    integral_const_mul,integral_const_mul]
  rfl

theorem row_variance (μ : Measure (ℝ×ℝ)) [IsGaussian μ] (a b : ℝ) :
    variance (rowMap a b) μ =
      b^2*firstMomentVariance μ+2*a*b*crossMomentCovariance μ+a^2*secondMomentVariance μ := by
  change variance (fun z : ℝ×ℝ => b*z.1+a*z.2) μ = _
  rw [variance_fun_add ((gaussian_first_memLp μ).const_mul b) ((gaussian_second_memLp μ).const_mul a),
    variance_const_mul,variance_const_mul,covariance_const_mul_left,covariance_const_mul_right]
  unfold firstMomentVariance secondMomentVariance crossMomentCovariance
  ring

/-- A nondegenerate Gaussian measure: a Gaussian law with positive first variance
and positive covariance determinant. -/
structure NondegenerateGaussianPair where
  law : Measure (ℝ×ℝ)
  gaussian : IsGaussian law
  first_pos : 0 < firstMomentVariance law
  determinant_pos : 0 < firstMomentVariance law*secondMomentVariance law-crossMomentCovariance law^2

instance (G : NondegenerateGaussianPair) : IsGaussian G.law := G.gaussian

def NondegenerateGaussianPair.covariance (G : NondegenerateGaussianPair) : SumDifference.Covariance :=
  ⟨firstMomentVariance G.law,secondMomentVariance G.law,crossMomentCovariance G.law,
    G.first_pos,G.determinant_pos⟩
def NondegenerateGaussianPair.mean (G : NondegenerateGaussianPair) : ℝ×ℝ :=
  (firstMean G.law,secondMean G.law)

theorem nondegenerate_projection (G : NondegenerateGaussianPair) (a b : ℝ) :
    G.law.map (rowMap a b) =
      gaussianReal (b*G.mean.1+a*G.mean.2) (projectionVariance G.covariance a b) := by
  rw [IsGaussian.map_eq_gaussianReal,row_mean,row_variance]
  congr 1
  apply NNReal.coe_injective
  change ((G.covariance.variance a b).toNNReal : ℝ) = G.covariance.variance a b
  exact Real.coe_toNNReal _ (projectionVariance G.covariance a b).property

/-- Full representation of an arbitrary nondegenerate Gaussian law by the integrated density. -/
theorem nondegenerate_representation (G : NondegenerateGaussianPair) :
    G.law = meanLaw G.covariance G.mean := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,dual_as_row L,
    nondegenerate_projection,mean_projection]

/-- Covariance moments of the constructed law, including arbitrary translations. -/
theorem mean_row_variance (S : SumDifference.Covariance) (m : ℝ×ℝ) (a b : ℝ) :
    variance (rowMap a b) (meanLaw S m) = S.variance a b := by
  rw [← variance_id_map (show AEMeasurable (rowMap a b) (meanLaw S m) from by fun_prop),
    mean_projection,variance_id_gaussianReal]
  rfl

theorem mean_first_variance (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    firstMomentVariance (meanLaw S m) = S.x := by
  simpa [firstMomentVariance,rowMap,SumDifference.Covariance.variance] using
    mean_row_variance S m 0 1

theorem mean_second_variance (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    secondMomentVariance (meanLaw S m) = S.y := by
  simpa [secondMomentVariance,rowMap,SumDifference.Covariance.variance] using
    mean_row_variance S m 1 0

theorem mean_cross_covariance (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    crossMomentCovariance (meanLaw S m) = S.z := by
  have hh := mean_row_variance S m 1 1
  rw [row_variance,mean_first_variance,mean_second_variance] at hh
  simp only [SumDifference.Covariance.variance,one_pow,one_mul,mul_one] at hh
  linarith

def gaussianPair (S : SumDifference.Covariance) (m : ℝ×ℝ) : NondegenerateGaussianPair where
  law := meanLaw S m
  gaussian := inferInstance
  first_pos := by rw [mean_first_variance]; exact S.x_pos
  determinant_pos := by
    rw [mean_first_variance,mean_second_variance,mean_cross_covariance]
    exact S.det_pos

theorem gaussianPair_covariance (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    (gaussianPair S m).covariance = S := by
  unfold NondegenerateGaussianPair.covariance
  simp only [gaussianPair,mean_first_variance,mean_second_variance,mean_cross_covariance]

end SumDifference.GaussianEntropy
