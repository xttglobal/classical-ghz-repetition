/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianProjectedCutoffs
import SumDifference.EntropyTransport

/-! Smooth compact entropy approximation for every nondegenerate
Gaussian law, with arbitrary means and all nonzero real projections. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff
namespace SumDifference.GaussianEntropy

def translatedCutoffDensity (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) (z : ℝ×ℝ) : ℝ :=
  gaussianCutoffDensity S n (z-m)

def translatedCutoffLaw (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) : Measure (ℝ×ℝ) :=
  (gaussianCutoffLaw S n).map (MeasurableEquiv.addRight m)

instance translatedCutoff_probability (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) :
    IsProbabilityMeasure (translatedCutoffLaw S m n) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.addRight m).measurable.aemeasurable

theorem translatedCutoff_law_density (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) :
    translatedCutoffLaw S m n = (volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (translatedCutoffDensity S m n z)) := by
  unfold translatedCutoffLaw gaussianCutoffLaw
  have hh := density_map_symm (volume.prod volume) (MeasurableEquiv.addRight m).symm
    ((translation_preserves_volume m).symm _) (fun z => ENNReal.ofReal (gaussianCutoffDensity S n z))
  simpa only [MeasurableEquiv.symm_symm,translatedCutoffDensity,MeasurableEquiv.coe_addRight,
    MeasurableEquiv.symm_addRight,sub_eq_add_neg,neg_neg] using hh

theorem translatedCutoff_smooth (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (translatedCutoffDensity S m n) :=
  (gaussianCutoff_smooth S n).comp (contDiff_id.sub contDiff_const)

theorem translatedCutoff_compact (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) :
    HasCompactSupport (translatedCutoffDensity S m n) := by
  have hh := (gaussianCutoff_compact S n).comp_homeomorph (Homeomorph.addRight (-m))
  convert hh using 1
  funext z
  simp only [translatedCutoffDensity,Function.comp_apply,Homeomorph.coe_addRight,sub_eq_add_neg]

theorem translatedCutoff_nonneg (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) (z : ℝ×ℝ) :
    0 ≤ translatedCutoffDensity S m n z := gaussianCutoff_nonneg S n _

theorem translatedCutoff_mass_one (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) :
    ∫ z, translatedCutoffDensity S m n z ∂volume.prod volume = 1 := by
  have hh := ((translation_preserves_volume m).symm (MeasurableEquiv.addRight m)).integral_comp'
    (gaussianCutoffDensity S n)
  exact hh.trans (gaussianCutoff_mass_one S n)

theorem translatedCutoff_entropy_integrable (S : SumDifference.Covariance) (m : ℝ×ℝ) (n : ℕ) :
    entropyIntegrable (translatedCutoffLaw S m n) (volume.prod volume) :=
  entropyIntegrable_map_equiv _ _ _ (translation_preserves_volume m)
    (gaussianCutoff_measure_entropy_integrable S n)

theorem translatedCutoff_joint_entropy (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    Tendsto (fun n => measureEntropy (translatedCutoffLaw S m n) (volume.prod volume))
      atTop (𝓝 (measureEntropy (meanLaw S m) (volume.prod volume))) := by
  unfold translatedCutoffLaw meanLaw
  simp_rw [measureEntropy_map_equiv _ _ _ (translation_preserves_volume m)]
  exact gaussianCutoff_joint_measure_entropy S

/-- Translation commutes with a linear projection after translating by its projected mean. -/
theorem map_row_translate (μ : Measure (ℝ×ℝ)) (m : ℝ×ℝ) (a b : ℝ) :
    (μ.map (MeasurableEquiv.addRight m)).map (rowMap a b) =
      (μ.map (rowMap a b)).map (MeasurableEquiv.addRight (b*m.1+a*m.2)) := by
  rw [Measure.map_map (by fun_prop) (MeasurableEquiv.addRight m).measurable]
  have he : (rowMap a b) ∘ (MeasurableEquiv.addRight m) =
      (MeasurableEquiv.addRight (b*m.1+a*m.2)) ∘ (rowMap a b) := by
    funext z
    change b*(z.1+m.1)+a*(z.2+m.2) = b*z.1+a*z.2+(b*m.1+a*m.2)
    ring
  rw [he,← Measure.map_map (MeasurableEquiv.addRight (b*m.1+a*m.2)).measurable (by fun_prop)]

theorem scalar_translation_preserves_volume (m : ℝ) :
    MeasurePreserving (MeasurableEquiv.addRight m) volume volume :=
  ⟨(MeasurableEquiv.addRight m).measurable,map_add_right_eq_self volume m⟩

theorem translatedCutoff_projection_entropy_eq (S : SumDifference.Covariance) (m : ℝ×ℝ)
    (n : ℕ) (a b : ℝ) :
    measureEntropy ((translatedCutoffLaw S m n).map (rowMap a b)) volume =
      measureEntropy ((gaussianCutoffLaw S n).map (rowMap a b)) volume := by
  unfold translatedCutoffLaw
  rw [map_row_translate]
  haveI : IsProbabilityMeasure ((gaussianCutoffLaw S n).map (rowMap a b)) :=
    Measure.isProbabilityMeasure_map (rowMap a b).measurable.aemeasurable
  exact measureEntropy_map_equiv _ _ _ (scalar_translation_preserves_volume _)

theorem mean_projection_entropy_eq (S : SumDifference.Covariance) (m : ℝ×ℝ) (a b : ℝ) :
    measureEntropy ((meanLaw S m).map (rowMap a b)) volume =
      measureEntropy ((covarianceLaw S).map (rowMap a b)) volume := by
  unfold meanLaw
  rw [map_row_translate]
  haveI : IsProbabilityMeasure ((covarianceLaw S).map (rowMap a b)) :=
    Measure.isProbabilityMeasure_map (rowMap a b).measurable.aemeasurable
  exact measureEntropy_map_equiv _ _ _ (scalar_translation_preserves_volume _)

theorem translatedCutoff_projection_entropy_integrable (S : SumDifference.Covariance)
    (m : ℝ×ℝ) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (n : ℕ) :
    entropyIntegrable ((translatedCutoffLaw S m n).map (rowMap a b)) volume := by
  unfold translatedCutoffLaw
  rw [map_row_translate]
  haveI : IsProbabilityMeasure ((gaussianCutoffLaw S n).map (rowMap a b)) :=
    Measure.isProbabilityMeasure_map (rowMap a b).measurable.aemeasurable
  exact entropyIntegrable_map_equiv _ _ _ (scalar_translation_preserves_volume _)
    (gaussianCutoff_projection_entropy_integrable S h n)

theorem translatedCutoff_projection_entropy (S : SumDifference.Covariance) (m : ℝ×ℝ)
    {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun n => measureEntropy ((translatedCutoffLaw S m n).map (rowMap a b)) volume)
      atTop (𝓝 (measureEntropy ((meanLaw S m).map (rowMap a b)) volume)) := by
  simp_rw [translatedCutoff_projection_entropy_eq,mean_projection_entropy_eq]
  exact gaussianCutoff_projection_measure_entropy S h

theorem translatedCutoff_joint_entropy_formula (S : SumDifference.Covariance) (m : ℝ×ℝ) :
    Tendsto (fun n => measureEntropy (translatedCutoffLaw S m n) (volume.prod volume))
      atTop (𝓝 (Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log S.det)) := by
  have hh := translatedCutoff_joint_entropy S m
  rw [mean_measure_entropy] at hh
  exact hh

theorem translatedCutoff_projection_entropy_formula (S : SumDifference.Covariance) (m : ℝ×ℝ)
    {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun n => measureEntropy ((translatedCutoffLaw S m n).map (rowMap a b)) volume)
      atTop (𝓝 ((1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1*S.variance a b))) := by
  have hh := translatedCutoff_projection_entropy S m h
  rw [mean_projection,gaussian_measure_entropy _ _ (projectionVariance_ne_zero _ h)] at hh
  exact hh

/-- One concrete sequence supplies the joint limit and every projected limit
simultaneously for an arbitrary nondegenerate Gaussian measure. -/
theorem nondegenerate_smooth_compact_entropy_approximation (G : NondegenerateGaussianPair) :
    ∃ ρ : ℕ → Measure (ℝ×ℝ),
      (∀ n, IsProbabilityMeasure (ρ n) ∧ entropyIntegrable (ρ n) (volume.prod volume) ∧
        ∃ f : ℝ×ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, 0 ≤ f z) ∧
          (∫ z, f z ∂volume.prod volume) = 1 ∧
          ρ n = (volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))) ∧
      Tendsto (fun n => measureEntropy (ρ n) (volume.prod volume)) atTop
        (𝓝 (measureEntropy G.law (volume.prod volume))) ∧
      (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
        (∀ n, entropyIntegrable ((ρ n).map (rowMap a b)) volume) ∧
        Tendsto (fun n => measureEntropy ((ρ n).map (rowMap a b)) volume) atTop
          (𝓝 (measureEntropy (G.law.map (rowMap a b)) volume))) := by
  refine ⟨translatedCutoffLaw G.covariance G.mean,?_,?_,?_⟩
  · intro n
    refine ⟨inferInstance,translatedCutoff_entropy_integrable _ _ n,
      translatedCutoffDensity G.covariance G.mean n,translatedCutoff_smooth _ _ n,
      translatedCutoff_compact _ _ n,translatedCutoff_nonneg _ _ n,
      translatedCutoff_mass_one _ _ n,translatedCutoff_law_density _ _ n⟩
  · rw [nondegenerate_representation G]
    exact translatedCutoff_joint_entropy _ _
  · intro a b h
    refine ⟨translatedCutoff_projection_entropy_integrable _ _ h,?_⟩
    rw [nondegenerate_representation G]
    exact translatedCutoff_projection_entropy _ _ h

end SumDifference.GaussianEntropy
