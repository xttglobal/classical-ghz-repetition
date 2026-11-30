/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianCoordinates
import SumDifference.MarginalDensity

/-! Projection entropy limits for the smooth compact Gaussian cutoff
laws. Fiber limits and dominating bounds are proved before entropy convergence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace SumDifference.GaussianEntropy
open SumDifference.LatticeTransport

def cutoffMarginal (S : SumDifference.Covariance) (a b c d : ℝ)
    (h : a*d-b*c = 1) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ q, gaussianCutoffDensity S n ((coordinateMeasurableEquiv a b c d h).symm (t,q)) ∂volume

theorem cutoffMarginal_measurable (S : SumDifference.Covariance) (a b c d : ℝ) (h) (n : ℕ) :
    Measurable (cutoffMarginal S a b c d h n) :=
  (((gaussianCutoff_smooth S n).continuous.measurable.comp
    (coordinateMeasurableEquiv a b c d h).symm.measurable).stronglyMeasurable.integral_prod_right').measurable

theorem cutoff_fiber_bound (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (n : ℕ) (t q : ℝ) :
    gaussianCutoffDensity S n ((coordinateMeasurableEquiv a b c d h).symm (t,q)) ≤
      covarianceDensity (coordinateCovariance S a b c d h) (t,q)/
        cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n := by
  unfold gaussianCutoffDensity normalizedCutoff
  rw [covarianceDensity_coordinate]
  have hh := mul_le_mul_of_nonneg_right
    (expandingCutoff_bounds n ((coordinateMeasurableEquiv a b c d h).symm (t,q))).2
    (covariance_density_pos (coordinateCovariance S a b c d h) (t,q)).le
  exact div_le_div_of_nonneg_right (by simpa only [one_mul] using hh) (gaussianCutoff_mass_pos S n).le

theorem cutoff_fiber_integrable (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (n : ℕ) (t : ℝ) :
    Integrable (fun q => gaussianCutoffDensity S n
      ((coordinateMeasurableEquiv a b c d h).symm (t,q))) volume := by
  apply ((covariance_fiber_integrable (coordinateCovariance S a b c d h) t).div_const
    (cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n)).mono'
  · exact ((gaussianCutoff_smooth S n).continuous.measurable.comp
      ((coordinateMeasurableEquiv a b c d h).symm.measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact Eventually.of_forall (fun q => by
      rw [Real.norm_of_nonneg (gaussianCutoff_nonneg S n _)]
      exact cutoff_fiber_bound S a b c d h n t q)

theorem cutoffMarginal_nonneg (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (n : ℕ) (t : ℝ) : 0 ≤ cutoffMarginal S a b c d h n t :=
  integral_nonneg (fun q => gaussianCutoff_nonneg S n _)

theorem cutoffMarginal_bound (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (n : ℕ) (t : ℝ) :
    cutoffMarginal S a b c d h n t ≤
      gaussianPDFReal 0 (firstVariance (coordinateCovariance S a b c d h)) t/
        cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n := by
  have hh := integral_mono (cutoff_fiber_integrable S a b c d h n t)
    ((covariance_fiber_integrable (coordinateCovariance S a b c d h) t).div_const
      (cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n))
    (fun q => cutoff_fiber_bound S a b c d h n t q)
  rw [integral_div,covariance_fiber_mass] at hh
  exact hh

/-- Each projected entropy integrand is integrable, including early cutoffs. -/
theorem cutoffMarginal_entropy_integrable (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (n : ℕ) : Integrable (fun t => Real.negMulLog (cutoffMarginal S a b c d h n t)) volume := by
  let T := coordinateCovariance S a b c d h
  let C := (cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n)⁻¹
  obtain ⟨K,hK⟩ := relative_entropy_bound C
  have hb : Integrable (fun t => C*‖Real.negMulLog (gaussianPDFReal 0 (firstVariance T) t)‖+
      K*gaussianPDFReal 0 (firstVariance T) t) volume :=
    ((gaussian_entropy_integrable _ _ (firstVariance_ne_zero T)).norm.const_mul C).add
      ((integrable_gaussianPDFReal _ _).const_mul K)
  apply hb.mono'
    (Real.continuous_negMulLog.measurable.comp (cutoffMarginal_measurable S a b c d h n)).aestronglyMeasurable
  exact Eventually.of_forall (fun t => negMulLog_domination
    (gaussianPDFReal_pos _ _ _ (firstVariance_ne_zero T)) (cutoffMarginal_nonneg S a b c d h n t)
    (by simpa only [C,inv_mul_eq_div] using cutoffMarginal_bound S a b c d h n t) hK)

/-- Each fiber converges by dominated convergence, then its normalizer tends to one. -/
theorem cutoffMarginal_tendsto (S : SumDifference.Covariance) (a b c d : ℝ) (h) (t : ℝ) :
    Tendsto (fun n => cutoffMarginal S a b c d h n t) atTop
      (𝓝 (gaussianPDFReal 0 (firstVariance (coordinateCovariance S a b c d h)) t)) := by
  let e := coordinateMeasurableEquiv a b c d h
  let T := coordinateCovariance S a b c d h
  have hraw : Tendsto (fun n => ∫ q, expandingCutoff n (e.symm (t,q))*covarianceDensity T (t,q) ∂volume)
      atTop (𝓝 (gaussianPDFReal 0 (firstVariance T) t)) := by
    rw [← covariance_fiber_mass T t]
    apply tendsto_integral_of_dominated_convergence (fun q => covarianceDensity T (t,q))
    · intro n
      exact (((expandingCutoff_smooth n).continuous.measurable.comp
        (e.symm.measurable.comp (measurable_const.prodMk measurable_id))).mul
          ((covariance_density_measurable T).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · exact covariance_fiber_integrable T t
    · intro n
      exact Eventually.of_forall (fun q => by
        rw [Real.norm_of_nonneg (mul_nonneg (expandingCutoff_bounds n _).1 (covariance_density_pos T _).le)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (expandingCutoff_bounds n _).2
          (covariance_density_pos T _).le)
    · exact Eventually.of_forall (fun q => by
        simpa only [one_mul] using (expandingCutoff_tendsto (e.symm (t,q))).mul
          (tendsto_const_nhds (x := covarianceDensity T (t,q))))
  have he : (fun n => cutoffMarginal S a b c d h n t) =
      (fun n => (∫ q, expandingCutoff n (e.symm (t,q))*covarianceDensity T (t,q) ∂volume)/
        cutoffMass (volume.prod volume) (covarianceDensity S) expandingCutoff n) := by
    funext n
    unfold cutoffMarginal gaussianCutoffDensity normalizedCutoff
    simp_rw [covarianceDensity_coordinate]
    rw [integral_div]
  rw [he]
  simpa only [div_one,Pi.div_def] using hraw.div (gaussianCutoff_mass_tendsto S) (by norm_num : (1 : ℝ) ≠ 0)

theorem cutoffMarginal_entropy_tendsto (S : SumDifference.Covariance) (a b c d : ℝ) (h) :
    Tendsto (fun n => densityEntropy (cutoffMarginal S a b c d h n) volume) atTop
      (𝓝 (densityEntropy (gaussianPDFReal 0 (firstVariance (coordinateCovariance S a b c d h))) volume)) := by
  let T := coordinateCovariance S a b c d h
  have hZe := (gaussianCutoff_mass_tendsto S).eventually
    (eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1))
  apply densityEntropy_tendsto_of_domination volume (gaussianPDFReal 0 (firstVariance T))
    (cutoffMarginal S a b c d h) 2
    (fun t => gaussianPDFReal_pos _ _ _ (firstVariance_ne_zero T))
    (integrable_gaussianPDFReal _ _) (gaussian_entropy_integrable _ _ (firstVariance_ne_zero T))
    (cutoffMarginal_measurable S a b c d h)
  · refine hZe.mono (fun n hn t => ⟨cutoffMarginal_nonneg S a b c d h n t,?_⟩)
    have hh := cutoffMarginal_bound S a b c d h n t
    have hz := gaussianCutoff_mass_pos S n
    apply hh.trans
    apply (div_le_iff₀ hz).mpr
    have hp := gaussianPDFReal_nonneg 0 (firstVariance T) t
    nlinarith
  · exact Eventually.of_forall (cutoffMarginal_tendsto S a b c d h)

/-- The fiber integral is the density of the projected cutoff law. -/
theorem cutoffMarginal_projection_law (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (n : ℕ) :
    (gaussianCutoffLaw S n).map (fun z : ℝ×ℝ => a*z.1+b*z.2) =
      volume.withDensity (fun t => ENNReal.ofReal (cutoffMarginal S a b c d h n t)) := by
  let e := coordinateMeasurableEquiv a b c d h
  have he := coordinateMeasurableEquiv_preserves_volume a b c d h
  have hfun : (fun z : ℝ×ℝ => a*z.1+b*z.2) = Prod.fst ∘ e := by
    funext z
    simp only [Function.comp_apply,e,coordinateMeasurableEquiv_apply]
  rw [hfun,← Measure.map_map measurable_fst e.measurable]
  have hm := density_map_symm (volume.prod volume) e.symm (he.symm e)
    (fun z => ENNReal.ofReal (gaussianCutoffDensity S n z))
  simp only [MeasurableEquiv.symm_symm] at hm
  have hmap : (gaussianCutoffLaw S n).map e =
      (volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (gaussianCutoffDensity S n (e.symm z))) := hm
  rw [hmap]
  exact map_fst_withDensity_real (fun z => gaussianCutoffDensity S n (e.symm z))
    ((gaussianCutoff_smooth S n).continuous.measurable.comp e.symm.measurable)
    (fun z => gaussianCutoff_nonneg S n _) (cutoff_fiber_integrable S a b c d h n)

theorem cutoffMarginal_projection_entropy (S : SumDifference.Covariance) (a b c d : ℝ) (h)
    (n : ℕ) :
    measureEntropy ((gaussianCutoffLaw S n).map (fun z : ℝ×ℝ => a*z.1+b*z.2)) volume =
      densityEntropy (cutoffMarginal S a b c d h n) volume := by
  rw [cutoffMarginal_projection_law S a b c d h]
  exact measureEntropy_withDensity _ _ (cutoffMarginal_measurable S a b c d h n)
    (cutoffMarginal_nonneg S a b c d h n)

theorem cutoffMarginal_projection_entropy_integrable (S : SumDifference.Covariance)
    (a b c d : ℝ) (h : a*d-b*c = 1) (n : ℕ) :
    entropyIntegrable ((gaussianCutoffLaw S n).map (fun z : ℝ×ℝ => a*z.1+b*z.2)) volume := by
  rw [cutoffMarginal_projection_law S a b c d h]
  exact entropyIntegrable_withDensity _ _ (cutoffMarginal_measurable S a b c d h n)
    (cutoffMarginal_nonneg S a b c d h n) (cutoffMarginal_entropy_integrable S a b c d h n)

theorem coordinate_projection_entropy (S : SumDifference.Covariance) (a b c d : ℝ) (h) :
    measureEntropy ((covarianceLaw S).map (fun z : ℝ×ℝ => a*z.1+b*z.2)) volume =
      densityEntropy (gaussianPDFReal 0 (firstVariance (coordinateCovariance S a b c d h))) volume := by
  have hrow : b ≠ 0 ∨ a ≠ 0 := by
    by_contra hh
    push Not at hh
    simp [hh.1,hh.2] at h
  have hvar : projectionVariance S b a = firstVariance (coordinateCovariance S a b c d h) := by
    apply NNReal.coe_injective
    rfl
  rw [covariance_projection,gaussian_measure_entropy _ _ (projectionVariance_ne_zero _ hrow),hvar,
    gaussian_density_entropy _ _ (firstVariance_ne_zero _)]

theorem coordinateCutoff_projection_measure_entropy (S : SumDifference.Covariance)
    (a b c d : ℝ) (h : a*d-b*c = 1) :
    Tendsto (fun n => measureEntropy ((gaussianCutoffLaw S n).map
      (fun z : ℝ×ℝ => a*z.1+b*z.2)) volume) atTop
      (𝓝 (measureEntropy ((covarianceLaw S).map (fun z : ℝ×ℝ => a*z.1+b*z.2)) volume)) := by
  simp_rw [cutoffMarginal_projection_entropy S a b c d h]
  rw [coordinate_projection_entropy S a b c d h]
  exact cutoffMarginal_entropy_tendsto S a b c d h

/-- Every nonzero real row admits determinant-one coordinates. Integer
primitive completion is needed only for the separate lattice limit. -/
theorem real_row_completion {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ℝ, a*d-b*c = 1 := by
  rcases h with ha | hb
  · refine ⟨0,a⁻¹,?_⟩
    simp [ha]
  · refine ⟨-b⁻¹,0,?_⟩
    simp [hb]

/-- Full projected entropy limit for the cutoff laws and every nonzero
real linear projection. -/
theorem gaussianCutoff_projection_measure_entropy (S : SumDifference.Covariance) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun n => measureEntropy ((gaussianCutoffLaw S n).map (rowMap a b)) volume)
      atTop (𝓝 (measureEntropy ((covarianceLaw S).map (rowMap a b)) volume)) := by
  obtain ⟨c,d,hcd⟩ := real_row_completion h.symm
  exact coordinateCutoff_projection_measure_entropy S b a c d hcd

theorem gaussianCutoff_projection_entropy_integrable (S : SumDifference.Covariance) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) (n : ℕ) :
    entropyIntegrable ((gaussianCutoffLaw S n).map (rowMap a b)) volume := by
  obtain ⟨c,d,hcd⟩ := real_row_completion h.symm
  exact cutoffMarginal_projection_entropy_integrable S b a c d hcd n

theorem gaussianCutoff_projection_entropy_formula (S : SumDifference.Covariance) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun n => measureEntropy ((gaussianCutoffLaw S n).map (rowMap a b)) volume)
      atTop (𝓝 ((1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*S.variance a b))) := by
  have hh := gaussianCutoff_projection_measure_entropy S h
  have hp : (covarianceLaw S).map (rowMap a b) = gaussianReal 0 (projectionVariance S a b) :=
    covariance_projection S a b
  rw [hp,gaussian_measure_entropy _ _ (projectionVariance_ne_zero _ h)] at hh
  exact hh

end SumDifference.GaussianEntropy
