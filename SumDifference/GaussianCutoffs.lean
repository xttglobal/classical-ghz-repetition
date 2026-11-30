/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EntropyConvergence

/-! Smooth, compactly supported Gaussian cutoffs, normalized by their
own mass. This module proves their joint entropy limit; projected cutoff
entropy limits are proved in `GaussianProjectedCutoffs` and arbitrary means
are covered in `GaussianTranslatedCutoffs`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff
namespace SumDifference.GaussianEntropy

def expandingBump (n : ℕ) : ContDiffBump ((0,0) : ℝ×ℝ) :=
  ⟨(n : ℝ)+1,(n : ℝ)+2,by positivity,by linarith⟩

def expandingCutoff (n : ℕ) (z : ℝ×ℝ) : ℝ := expandingBump n z

theorem expandingCutoff_bounds (n : ℕ) (z : ℝ×ℝ) :
    0 ≤ expandingCutoff n z ∧ expandingCutoff n z ≤ 1 :=
  ⟨(expandingBump n).nonneg,(expandingBump n).le_one⟩

theorem expandingCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (expandingCutoff n) :=
  (expandingBump n).contDiff

theorem expandingCutoff_compact (n : ℕ) : HasCompactSupport (expandingCutoff n) :=
  (expandingBump n).hasCompactSupport

theorem expandingCutoff_tendsto (z : ℝ×ℝ) :
    Tendsto (fun n => expandingCutoff n z) atTop (𝓝 1) := by
  have he : ∀ᶠ n : ℕ in atTop, ‖z‖ ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop ‖z‖)
  have hh : ∀ᶠ n in atTop, expandingCutoff n z = 1 := he.mono (fun n hn => by
    apply (expandingBump n).one_of_mem_closedBall
    rw [Metric.mem_closedBall]
    change dist z (0 : ℝ×ℝ) ≤ (expandingBump n).rIn
    rw [dist_zero_right]
    change ‖z‖ ≤ (n : ℝ)+1
    linarith)
  exact tendsto_const_nhds.congr' (hh.mono (fun _ hn => hn.symm))

/-- The covariance density is smooth. -/
theorem covariance_density_smooth (S : SumDifference.Covariance) :
    ContDiff ℝ ∞ (covarianceDensity S) := by
  unfold covarianceDensity productDensity gaussianPDFReal
  change ContDiff ℝ ∞ (fun z : ℝ×ℝ =>
    (Real.sqrt (2*Real.pi*(firstVariance S : ℝ)))⁻¹*
      Real.exp (-(z.1-0)^2/(2*(firstVariance S : ℝ))) *
    ((Real.sqrt (2*Real.pi*(conditionalVariance S : ℝ)))⁻¹*
      Real.exp (-((z.2-(S.z/S.x)*z.1)-0)^2/(2*(conditionalVariance S : ℝ)))))
  fun_prop

def gaussianCutoffDensity (S : SumDifference.Covariance) (n : ℕ) : ℝ×ℝ → ℝ :=
  normalizedCutoff (volume.prod volume) (covarianceDensity S) expandingCutoff n

theorem gaussianCutoff_smooth (S : SumDifference.Covariance) (n : ℕ) :
    ContDiff ℝ ∞ (gaussianCutoffDensity S n) :=
  ((expandingCutoff_smooth n).mul (covariance_density_smooth S)).div_const _

theorem gaussianCutoff_compact (S : SumDifference.Covariance) (n : ℕ) :
    HasCompactSupport (gaussianCutoffDensity S n) := by
  convert (expandingCutoff_compact n).mul_right
    (f' := fun z => covarianceDensity S z/
      cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n) using 1
  all_goals first
    | rfl
    | (funext z; simp only [gaussianCutoffDensity,normalizedCutoff,Pi.mul_apply,mul_div_assoc])

theorem gaussianCutoff_mass_pos (S : SumDifference.Covariance) (n : ℕ) :
    0 < cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n := by
  have hc : Continuous (fun z => expandingCutoff n z*covarianceDensity S z) :=
    (expandingCutoff_smooth n).continuous.mul (covariance_density_smooth S).continuous
  have hcomp : HasCompactSupport (fun z => expandingCutoff n z*covarianceDensity S z) :=
    (expandingCutoff_compact n).mul_right
  have hz : expandingCutoff n ((0,0) : ℝ×ℝ) = 1 := by
    apply (expandingBump n).one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_self]
    exact (expandingBump n).rIn_pos.le
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp
    (fun z => mul_nonneg (expandingCutoff_bounds n z).1 (covariance_density_pos S z).le)
    (by rw [hz,one_mul]; exact (covariance_density_pos S (0,0)).ne')

theorem gaussianCutoff_nonneg (S : SumDifference.Covariance) (n : ℕ) (z : ℝ×ℝ) :
    0 ≤ gaussianCutoffDensity S n z :=
  div_nonneg (mul_nonneg (expandingCutoff_bounds n z).1 (covariance_density_pos S z).le)
    (gaussianCutoff_mass_pos S n).le

theorem gaussianCutoff_mass_one (S : SumDifference.Covariance) (n : ℕ) :
    ∫ z, gaussianCutoffDensity S n z ∂volume.prod volume = 1 :=
  normalizedCutoff_mass _ _ _ n (gaussianCutoff_mass_pos S n).ne'

theorem gaussianCutoff_density_integrable (S : SumDifference.Covariance) (n : ℕ) :
    Integrable (gaussianCutoffDensity S n) (volume.prod volume) :=
  (gaussianCutoff_smooth S n).continuous.integrable_of_hasCompactSupport
    (gaussianCutoff_compact S n)

theorem gaussianCutoff_entropy_integrable (S : SumDifference.Covariance) (n : ℕ) :
    Integrable (fun z => Real.negMulLog (gaussianCutoffDensity S n z)) (volume.prod volume) := by
  have hc : Continuous (fun z => Real.negMulLog (gaussianCutoffDensity S n z)) :=
    Real.continuous_negMulLog.comp (gaussianCutoff_smooth S n).continuous
  exact hc.integrable_of_hasCompactSupport
    ((gaussianCutoff_compact S n).comp_left Real.negMulLog_zero)

/-- The normalized cutoff as a probability measure. -/
def gaussianCutoffLaw (S : SumDifference.Covariance) (n : ℕ) : Measure (ℝ×ℝ) :=
  (volume.prod volume).withDensity (fun z => ENNReal.ofReal (gaussianCutoffDensity S n z))

instance gaussianCutoffLaw_probability (S : SumDifference.Covariance) (n : ℕ) :
    IsProbabilityMeasure (gaussianCutoffLaw S n) := by
  apply isProbabilityMeasure_iff.mpr
  rw [gaussianCutoffLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussianCutoff_density_integrable S n)
      (Eventually.of_forall (gaussianCutoff_nonneg S n)),gaussianCutoff_mass_one]
  norm_num

theorem gaussianCutoff_measure_entropy (S : SumDifference.Covariance) (n : ℕ) :
    measureEntropy (gaussianCutoffLaw S n) (volume.prod volume) =
      densityEntropy (gaussianCutoffDensity S n) (volume.prod volume) :=
  measureEntropy_withDensity _ _ (gaussianCutoff_smooth S n).continuous.measurable
    (gaussianCutoff_nonneg S n)

theorem gaussianCutoff_measure_entropy_integrable (S : SumDifference.Covariance) (n : ℕ) :
    entropyIntegrable (gaussianCutoffLaw S n) (volume.prod volume) :=
  entropyIntegrable_withDensity _ _ (gaussianCutoff_smooth S n).continuous.measurable
    (gaussianCutoff_nonneg S n) (gaussianCutoff_entropy_integrable S n)

theorem gaussianCutoff_mass_tendsto (S : SumDifference.Covariance) :
    Tendsto (cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff)
      atTop (𝓝 1) :=
  cutoffMass_tendsto _ _ _ (fun z => (covariance_density_pos S z).le)
    (covariance_density_measurable S) (covariance_density_integrable S) (covariance_density_mass S)
    (fun n => (expandingCutoff_smooth n).continuous.measurable) expandingCutoff_bounds
    (Eventually.of_forall expandingCutoff_tendsto)

/-- These are compactly supported probability densities for every sufficiently
large cutoff, as needed before applying the lattice approximation theorem. -/
theorem gaussianCutoff_eventually_probability (S : SumDifference.Covariance) :
    ∀ᶠ n in atTop, (∀ z, 0 ≤ gaussianCutoffDensity S n z) ∧
      (∫ z, gaussianCutoffDensity S n z ∂volume.prod volume) = 1 := by
  have he := (gaussianCutoff_mass_tendsto S).eventually
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  refine he.mono (fun n hn => ⟨?_,?_⟩)
  · intro z
    exact div_nonneg (mul_nonneg (expandingCutoff_bounds n z).1 (covariance_density_pos S z).le) hn.le
  · exact normalizedCutoff_mass _ _ _ n hn.ne'

/-- Joint differential entropy of the normalized smooth compact Gaussian
cutoffs converges to the Gaussian joint entropy. -/
theorem gaussianCutoff_joint_entropy (S : SumDifference.Covariance) :
    Tendsto (fun n => densityEntropy (gaussianCutoffDensity S n) (volume.prod volume))
      atTop (𝓝 (Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log S.det)) := by
  have hh := normalizedCutoff_entropy_tendsto (volume.prod volume) (covarianceDensity S)
    expandingCutoff (covariance_density_pos S) (covariance_density_measurable S)
    (covariance_density_integrable S) (covariance_entropy_integrable S) (covariance_density_mass S)
    (fun n => (expandingCutoff_smooth n).continuous.measurable) expandingCutoff_bounds
    (Eventually.of_forall expandingCutoff_tendsto)
  rw [covariance_density_entropy] at hh
  exact hh

/-- The same limit stated intrinsically for the constructed probability laws. -/
theorem gaussianCutoff_joint_measure_entropy (S : SumDifference.Covariance) :
    Tendsto (fun n => measureEntropy (gaussianCutoffLaw S n) (volume.prod volume))
      atTop (𝓝 (measureEntropy (covarianceLaw S) (volume.prod volume))) := by
  simp_rw [gaussianCutoff_measure_entropy]
  rw [covarianceLaw,measureEntropy_withDensity _ _ (covariance_density_measurable S)
    (fun z => (covariance_density_pos S z).le),covariance_density_entropy]
  exact gaussianCutoff_joint_entropy S

end SumDifference.GaussianEntropy
