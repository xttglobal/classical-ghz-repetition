/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import SumDifference.CovarianceOptimization

/-! Differential entropy of the real Gaussian density, evaluated as a
Lebesgue integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SumDifference.GaussianEntropy

def densityEntropy {α : Type*} [MeasurableSpace α] (f : α → ℝ) (ν : Measure α) : ℝ :=
  ∫ x, Real.negMulLog (f x) ∂ν

theorem gaussian_log_density (μ : ℝ) (v : NNReal) (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal μ v x) =
      -(1/2 : ℝ)*Real.log (2*Real.pi*(v : ℝ))-(x-μ)^2/(2*(v : ℝ)) := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v from pos_iff_ne_zero.mpr hv)
  have hp : 0 < 2*Real.pi*(v : ℝ) := by positivity
  rw [gaussianPDFReal,Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_inv,
    Real.log_sqrt hp.le,Real.log_exp]
  ring

theorem gaussian_centered_square_integrable (μ : ℝ) (v : NNReal) :
    Integrable (fun x : ℝ => (x-μ)^2) (gaussianReal μ v) := by
  have h := (memLp_id_gaussianReal (μ := μ) (v := v) 2).sub (memLp_const μ)
  exact h.integrable_sq

theorem gaussian_centered_square_integral (μ : ℝ) (v : NNReal) :
    ∫ x, (x-μ)^2 ∂gaussianReal μ v = (v : ℝ) := by
  have hh := variance_fun_id_gaussianReal (μ := μ) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hh
  exact hh

theorem gaussian_log_integrable (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    Integrable (fun x => Real.log (gaussianPDFReal μ v x)) (gaussianReal μ v) := by
  simp_rw [gaussian_log_density μ v hv]
  exact (integrable_const _).sub ((gaussian_centered_square_integrable μ v).div_const _)

theorem gaussian_log_integral (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    ∫ x, Real.log (gaussianPDFReal μ v x) ∂gaussianReal μ v =
      -(1/2 : ℝ)*Real.log (2*Real.pi*(v : ℝ))-(1/2 : ℝ) := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp_rw [gaussian_log_density μ v hv]
  rw [integral_sub (integrable_const _)
    ((gaussian_centered_square_integrable μ v).div_const _),integral_const,
    integral_div,gaussian_centered_square_integral]
  simp only [probReal_univ,one_smul]
  field_simp [hvR]

theorem gaussian_entropy_integrable (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    Integrable (fun x => Real.negMulLog (gaussianPDFReal μ v x)) volume := by
  have h := (gaussian_log_integrable μ v hv).neg
  rw [gaussianReal_of_var_ne_zero μ hv] at h
  have hh := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ v)
    (Filter.Eventually.of_forall (fun _ => gaussianPDF_lt_top))).mp h
  simpa [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg μ v _),
    Real.negMulLog_def,smul_eq_mul] using hh

/-- The usual scalar Gaussian entropy, for its density and Lebesgue measure. -/
theorem gaussian_density_entropy (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    densityEntropy (gaussianPDFReal μ v) volume =
      (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*(v : ℝ)) := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v from pos_iff_ne_zero.mpr hv)
  have hp : 0 < 2*Real.pi*(v : ℝ) := by positivity
  have he : densityEntropy (gaussianPDFReal μ v) volume =
      ∫ x, -Real.log (gaussianPDFReal μ v x) ∂gaussianReal μ v := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    unfold densityEntropy
    apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.negMulLog_def,smul_eq_mul]
  rw [he,integral_neg,gaussian_log_integral μ v hv]
  have hm : 2*Real.pi*Real.exp 1*(v : ℝ) = (2*Real.pi*(v : ℝ))*Real.exp 1 := by ring
  rw [hm,Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

def productDensity (μ₁ : ℝ) (v₁ : NNReal) (μ₂ : ℝ) (v₂ : NNReal) (z : ℝ×ℝ) : ℝ :=
  gaussianPDFReal μ₁ v₁ z.1 * gaussianPDFReal μ₂ v₂ z.2

theorem product_entropy_integrable (μ₁ : ℝ) (v₁ : NNReal) (μ₂ : ℝ) (v₂ : NNReal)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Integrable (fun z => Real.negMulLog (productDensity μ₁ v₁ μ₂ v₂ z)) (volume.prod volume) := by
  have h₁ := (gaussian_entropy_integrable μ₁ v₁ hv₁).mul_prod (integrable_gaussianPDFReal μ₂ v₂)
  have h₂ := (integrable_gaussianPDFReal μ₁ v₁).mul_prod (gaussian_entropy_integrable μ₂ v₂ hv₂)
  have hh := h₁.add h₂
  convert hh using 1
  · congr 1
  · funext z
    simp only [productDensity,Real.negMulLog_mul,Pi.add_apply]
    ring

theorem product_density_entropy (μ₁ : ℝ) (v₁ : NNReal) (μ₂ : ℝ) (v₂ : NNReal)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    densityEntropy (productDensity μ₁ v₁ μ₂ v₂) (volume.prod volume) =
      (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*(v₁ : ℝ))+
      (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*(v₂ : ℝ)) := by
  have h₁ := (gaussian_entropy_integrable μ₁ v₁ hv₁).mul_prod (integrable_gaussianPDFReal μ₂ v₂)
  have h₂ := (integrable_gaussianPDFReal μ₁ v₁).mul_prod (gaussian_entropy_integrable μ₂ v₂ hv₂)
  unfold densityEntropy
  simp_rw [productDensity,Real.negMulLog_mul]
  have h₁' : Integrable (fun z : ℝ×ℝ => gaussianPDFReal μ₂ v₂ z.2 *
      Real.negMulLog (gaussianPDFReal μ₁ v₁ z.1)) (volume.prod volume) := by
    simpa only [mul_comm] using h₁
  rw [integral_add h₁' h₂]
  have he : (fun z : ℝ×ℝ => gaussianPDFReal μ₂ v₂ z.2 *
      Real.negMulLog (gaussianPDFReal μ₁ v₁ z.1)) =
      fun z => Real.negMulLog (gaussianPDFReal μ₁ v₁ z.1)*gaussianPDFReal μ₂ v₂ z.2 := by
    funext z; ring
  rw [he,integral_prod_mul (fun x => Real.negMulLog (gaussianPDFReal μ₁ v₁ x))
    (gaussianPDFReal μ₂ v₂),integral_prod_mul (gaussianPDFReal μ₁ v₁)
    (fun x => Real.negMulLog (gaussianPDFReal μ₂ v₂ x)),
    integral_gaussianPDFReal_eq_one μ₁ hv₁,integral_gaussianPDFReal_eq_one μ₂ hv₂,mul_one,one_mul]
  exact congrArg₂ (·+·) (gaussian_density_entropy μ₁ v₁ hv₁) (gaussian_density_entropy μ₂ v₂ hv₂)

/-- Translation of the second coordinate by a multiple of the first. -/
def shear (c : ℝ) : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ) where
  toFun z := (z.1,z.2-c*z.1)
  invFun z := (z.1,z.2+c*z.1)
  left_inv z := by apply Prod.ext <;> simp
  right_inv z := by apply Prod.ext <;> simp
  measurable_toFun := by
    change Measurable (fun z : ℝ×ℝ => (z.1,z.2-c*z.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ×ℝ => (z.1,z.2+c*z.1))
    fun_prop

theorem shear_preserves_volume (c : ℝ) :
    MeasurePreserving (shear c) (volume.prod volume) (volume.prod volume) := by
  have hh : MeasurePreserving (fun z : ℝ×ℝ => (z.1,z.2-c*z.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y : ℝ => y-c*x) (by fun_prop)
    (Filter.Eventually.of_forall (fun x => by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-(c*x))))
  exact hh

theorem shear_entropy (f : ℝ×ℝ → ℝ) (c : ℝ) :
    densityEntropy (fun z => f (shear c z)) (volume.prod volume) =
      densityEntropy f (volume.prod volume) :=
  (shear_preserves_volume c).integral_comp' (fun z => Real.negMulLog (f z))

def firstVariance (S : SumDifference.Covariance) : NNReal := ⟨S.x,S.x_pos.le⟩
def conditionalVariance (S : SumDifference.Covariance) : NNReal :=
  ⟨S.det/S.x,(div_pos S.det_pos S.x_pos).le⟩

theorem firstVariance_ne_zero (S : SumDifference.Covariance) : firstVariance S ≠ 0 := by
  apply NNReal.coe_ne_zero.mp
  exact S.x_pos.ne'

theorem conditionalVariance_ne_zero (S : SumDifference.Covariance) : conditionalVariance S ≠ 0 := by
  apply NNReal.coe_ne_zero.mp
  exact (div_pos S.det_pos S.x_pos).ne'

/-- Cholesky form of the centered bivariate Gaussian density. -/
def covarianceDensity (S : SumDifference.Covariance) (z : ℝ×ℝ) : ℝ :=
  productDensity 0 (firstVariance S) 0 (conditionalVariance S) (shear (S.z/S.x) z)

theorem covariance_density_pos (S : SumDifference.Covariance) (z : ℝ×ℝ) :
    0 < covarianceDensity S z :=
  mul_pos (gaussianPDFReal_pos _ _ _ (firstVariance_ne_zero S))
    (gaussianPDFReal_pos _ _ _ (conditionalVariance_ne_zero S))

theorem covariance_density_integrable (S : SumDifference.Covariance) :
    Integrable (covarianceDensity S) (volume.prod volume) :=
  ((shear_preserves_volume (S.z/S.x)).integrable_comp_emb
    (shear (S.z/S.x)).measurableEmbedding).mpr
      ((integrable_gaussianPDFReal 0 (firstVariance S)).mul_prod
        (integrable_gaussianPDFReal 0 (conditionalVariance S)))

theorem covariance_density_mass (S : SumDifference.Covariance) :
    ∫ z, covarianceDensity S z ∂volume.prod volume = 1 := by
  change (∫ z, productDensity 0 (firstVariance S) 0 (conditionalVariance S)
    (shear (S.z/S.x) z) ∂volume.prod volume) = _
  rw [(shear_preserves_volume (S.z/S.x)).integral_comp']
  unfold productDensity
  rw [integral_prod_mul (gaussianPDFReal 0 (firstVariance S))
    (gaussianPDFReal 0 (conditionalVariance S)),
    integral_gaussianPDFReal_eq_one _ (firstVariance_ne_zero S),
    integral_gaussianPDFReal_eq_one _ (conditionalVariance_ne_zero S),one_mul]

theorem covariance_entropy_integrable (S : SumDifference.Covariance) :
    Integrable (fun z => Real.negMulLog (covarianceDensity S z)) (volume.prod volume) := by
  exact ((shear_preserves_volume (S.z/S.x)).integrable_comp_emb
    (shear (S.z/S.x)).measurableEmbedding).mpr
      (product_entropy_integrable _ _ _ _ (firstVariance_ne_zero S) (conditionalVariance_ne_zero S))

/-- Joint Gaussian entropy with its exact covariance determinant. -/
theorem covariance_density_entropy (S : SumDifference.Covariance) :
    densityEntropy (covarianceDensity S) (volume.prod volume) =
      Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log S.det := by
  change densityEntropy (fun z => productDensity 0 (firstVariance S) 0 (conditionalVariance S)
    (shear (S.z/S.x) z)) (volume.prod volume) = _
  rw [shear_entropy,product_density_entropy _ _ _ _
    (firstVariance_ne_zero S) (conditionalVariance_ne_zero S)]
  change (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*S.x)+
    (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*(S.det/S.x)) = _
  have hA : 0 < 2*Real.pi*Real.exp 1 := by positivity
  have hd : 0 < S.det := S.det_pos
  rw [Real.log_mul hA.ne' S.x_pos.ne',
    Real.log_mul hA.ne' (div_pos hd S.x_pos).ne',
    Real.log_div hd.ne' S.x_pos.ne']
  ring

end SumDifference.GaussianEntropy
