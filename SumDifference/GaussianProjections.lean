/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianEntropy

/-! The Cholesky density is the image of independent Gaussian laws.
Every real linear projection has its covariance Gaussian law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SumDifference.GaussianEntropy

/-- Density transport under a measure-preserving measurable equivalence. -/
theorem density_map_symm {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (e : α ≃ᵐ α) (he : MeasurePreserving e ν ν) (f : α → ENNReal) :
    (ν.withDensity f).map e.symm = ν.withDensity (fun x => f (e x)) := by
  ext A hA
  rw [e.symm.map_apply,withDensity_apply _ (e.symm.measurable hA),withDensity_apply _ hA]
  have hset : e.symm ⁻¹' A = e '' A := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change e.symm (e y) ∈ A
      simpa only [e.symm_apply_apply] using hy
  rw [hset]
  exact (he.setLIntegral_comp_emb e.measurableEmbedding f A).symm

theorem product_gaussians_density (μ₁ : ℝ) (v₁ : NNReal) (μ₂ : ℝ) (v₂ : NNReal)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂) =
      (volume.prod volume).withDensity (fun z => ENNReal.ofReal (productDensity μ₁ v₁ μ₂ v₂ z)) := by
  rw [gaussianReal_of_var_ne_zero μ₁ hv₁,gaussianReal_of_var_ne_zero μ₂ hv₂,
    prod_withDensity (measurable_gaussianPDF μ₁ v₁) (measurable_gaussianPDF μ₂ v₂)]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ₁ v₁ z.1)).symm

def independentLaw (S : SumDifference.Covariance) : Measure (ℝ×ℝ) :=
  (gaussianReal 0 (firstVariance S)).prod (gaussianReal 0 (conditionalVariance S))

instance independentLaw_probability (S : SumDifference.Covariance) :
    IsProbabilityMeasure (independentLaw S) := by
  unfold independentLaw
  infer_instance

/-- The law with the already integrated Cholesky density. -/
def covarianceLaw (S : SumDifference.Covariance) : Measure (ℝ×ℝ) :=
  (volume.prod volume).withDensity (fun z => ENNReal.ofReal (covarianceDensity S z))

theorem covarianceLaw_eq_map (S : SumDifference.Covariance) :
    covarianceLaw S = (independentLaw S).map (shear (S.z/S.x)).symm := by
  rw [independentLaw,product_gaussians_density _ _ _ _
    (firstVariance_ne_zero S) (conditionalVariance_ne_zero S),
    density_map_symm _ _ (shear_preserves_volume (S.z/S.x))]
  rfl

instance covarianceLaw_probability (S : SumDifference.Covariance) :
    IsProbabilityMeasure (covarianceLaw S) := by
  rw [covarianceLaw_eq_map]
  exact Measure.isProbabilityMeasure_map (shear (S.z/S.x)).symm.measurable.aemeasurable

theorem independent_first_hasLaw (S : SumDifference.Covariance) :
    HasLaw Prod.fst (gaussianReal 0 (firstVariance S)) (independentLaw S) :=
  ⟨measurable_fst.aemeasurable,measurePreserving_fst.map_eq⟩

theorem independent_second_hasLaw (S : SumDifference.Covariance) :
    HasLaw Prod.snd (gaussianReal 0 (conditionalVariance S)) (independentLaw S) :=
  ⟨measurable_snd.aemeasurable,measurePreserving_snd.map_eq⟩

def projectionVariance (S : SumDifference.Covariance) (a b : ℝ) : NNReal :=
  ⟨S.variance a b, by
    rcases eq_or_ne a 0 with rfl | ha
    · rcases eq_or_ne b 0 with rfl | hb
      · simp [SumDifference.Covariance.variance]
      · exact (S.variance_pos (Or.inr hb)).le
    · exact (S.variance_pos (Or.inl ha)).le⟩

theorem projectionVariance_ne_zero (S : SumDifference.Covariance) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) : projectionVariance S a b ≠ 0 :=
  NNReal.coe_ne_zero.mp (S.variance_pos h).ne'

theorem cholesky_variance (S : SumDifference.Covariance) (a b : ℝ) :
    (b+a*(S.z/S.x))^2*S.x+a^2*(S.det/S.x) = S.variance a b := by
  have hx := S.x_pos.ne'
  unfold SumDifference.Covariance.det SumDifference.Covariance.variance
  field_simp
  <;> ring

theorem independent_linear_projection (S : SumDifference.Covariance) (a b : ℝ) :
    (independentLaw S).map (fun z : ℝ×ℝ => (b+a*(S.z/S.x))*z.1+a*z.2) =
      gaussianReal 0 (projectionVariance S a b) := by
  have hX := gaussianReal_const_mul (independent_first_hasLaw S) (b+a*(S.z/S.x))
  have hY := gaussianReal_const_mul (independent_second_hasLaw S) a
  have hi : IndepFun (fun z : ℝ×ℝ => (b+a*(S.z/S.x))*z.1)
      (fun z : ℝ×ℝ => a*z.2) (independentLaw S) :=
    indepFun_prod (by fun_prop) (by fun_prop)
  have hh := gaussianReal_add_gaussianReal_of_indepFun hi hX.map_eq hY.map_eq
  have hv : (NNReal.mk ((b+a*(S.z/S.x))^2) (sq_nonneg _) * firstVariance S)+
      (NNReal.mk (a^2) (sq_nonneg _) * conditionalVariance S) = projectionVariance S a b := by
    apply Subtype.ext
    exact cholesky_variance S a b
  simpa only [Pi.add_def,mul_zero,add_zero,hv] using hh

/-- Law of every real linear projection of the joint covariance density. -/
theorem covariance_projection (S : SumDifference.Covariance) (a b : ℝ) :
    (covarianceLaw S).map (fun z : ℝ×ℝ => b*z.1+a*z.2) =
      gaussianReal 0 (projectionVariance S a b) := by
  rw [covarianceLaw_eq_map,Measure.map_map (by fun_prop) (shear (S.z/S.x)).symm.measurable]
  have he : ((fun z : ℝ×ℝ => b*z.1+a*z.2) ∘ (shear (S.z/S.x)).symm) =
      (fun z : ℝ×ℝ => (b+a*(S.z/S.x))*z.1+a*z.2) := by
    funext z
    change b*z.1+a*(z.2+(S.z/S.x)*z.1) = _
    ring
  rw [he]
  exact independent_linear_projection S a b

end SumDifference.GaussianEntropy
