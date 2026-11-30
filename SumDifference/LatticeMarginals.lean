/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.LatticeMesh
import SumDifference.MarginalDensity
/-! First marginals of compact grid-step density laws: global fiber
integrability, pointwise density convergence, compact entropy domination,
all-index RN entropy integrability and intrinsic projected entropy convergence.
Connecting these density laws to integer projection Shannon entropy is a
separate step. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SumDifference.LatticeMesh
open SumDifference.GaussianEntropy

def scalarBall (R : ℝ) : Set ℝ := Metric.closedBall 0 R

theorem prod_ball_indicator_snd (R C : ℝ) (hC : 0 ≤ C) (t q : ℝ) :
    (Metric.closedBall (0 : ℝ×ℝ) R).indicator (fun _ => C) (t,q) ≤
      (scalarBall R).indicator (fun _ => C) q := by
  by_cases hq : q ∈ scalarBall R
  · rw [Set.indicator_of_mem hq]
    by_cases hz : (t,q) ∈ Metric.closedBall (0 : ℝ×ℝ) R
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      exact hC
  · rw [Set.indicator_of_notMem hq]
    have hz : (t,q) ∉ Metric.closedBall (0 : ℝ×ℝ) R := by
      intro hz
      apply hq
      rw [scalarBall,Metric.mem_closedBall,dist_zero_right]
      rw [Metric.mem_closedBall,dist_zero_right] at hz
      exact (norm_snd_le (t,q)).trans hz
    rw [Set.indicator_of_notMem hz]

theorem compact_grid_common_bound (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
      (∀ z, ‖f z‖ ≤ (Metric.closedBall (0 : ℝ×ℝ) R).indicator (fun _ => C) z) ∧
      (∀ n z, ‖meshSample f n z‖ ≤
        (Metric.closedBall (0 : ℝ×ℝ) R).indicator (fun _ => C) z) := by
  obtain ⟨R,C,hR,hC,hb⟩ := meshSample_common_bound f hf hc
  refine ⟨R,C,hR,hC,?_,hb⟩
  intro z
  exact le_of_tendsto ((meshSample_tendsto f hf z).norm)
    (Eventually.of_forall (fun n => hb n z))

theorem bounded_fiber_integrable (F : ℝ×ℝ → ℝ) (hm : Measurable F)
    (R C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, ‖F z‖ ≤ (Metric.closedBall (0 : ℝ×ℝ) R).indicator (fun _ => C) z) (t : ℝ) :
    Integrable (fun q => F (t,q)) volume := by
  apply ((integrableOn_const (C := C) (isCompact_closedBall (0 : ℝ) R).measure_ne_top).integrable_indicator
    Metric.isClosed_closedBall.measurableSet).mono'
  · exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall (fun q => (hb (t,q)).trans (prod_ball_indicator_snd R C hC t q))

/-- One compact outer support and an explicit finite marginal bound. -/
theorem bounded_fiber_integral_bound (F : ℝ×ℝ → ℝ) (hm : Measurable F)
    (R C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, ‖F z‖ ≤ (Metric.closedBall (0 : ℝ×ℝ) R).indicator (fun _ => C) z) (t : ℝ) :
    ‖∫ q, F (t,q) ∂volume‖ ≤ (scalarBall R).indicator
      (fun _ => volume.real (scalarBall R)*C) t := by
  by_cases ht : t ∈ scalarBall R
  · rw [Set.indicator_of_mem ht]
    calc
      ‖∫ q, F (t,q) ∂volume‖ ≤ ∫ q, ‖F (t,q)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ q, (scalarBall R).indicator (fun _ => C) q ∂volume := by
        apply integral_mono (bounded_fiber_integrable F hm R C hC hb t).norm
          ((integrableOn_const (C := C) (isCompact_closedBall (0 : ℝ) R).measure_ne_top).integrable_indicator
            Metric.isClosed_closedBall.measurableSet)
        intro q
        exact (hb (t,q)).trans (prod_ball_indicator_snd R C hC t q)
      _ = volume.real (scalarBall R)*C := by
        change (∫ q, (Metric.closedBall (0 : ℝ) R).indicator (fun _ => C) q ∂volume) =
          volume.real (Metric.closedBall (0 : ℝ) R)*C
        rw [integral_indicator Metric.isClosed_closedBall.measurableSet,setIntegral_const,smul_eq_mul]
  · rw [Set.indicator_of_notMem ht]
    have hz (q : ℝ) : F (t,q) = 0 := by
      have hn : (t,q) ∉ Metric.closedBall (0 : ℝ×ℝ) R := by
        intro hn
        apply ht
        rw [scalarBall,Metric.mem_closedBall,dist_zero_right]
        rw [Metric.mem_closedBall,dist_zero_right] at hn
        exact (norm_fst_le (t,q)).trans hn
      have hh := hb (t,q)
      rw [Set.indicator_of_notMem hn] at hh
      exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    simp only [hz,integral_zero,norm_zero,le_refl]

def rawGridMarginal (f : ℝ×ℝ → ℝ) (n : ℕ) (t : ℝ) := ∫ q, meshSample f n (t,q) ∂volume

def compactMarginal (f : ℝ×ℝ → ℝ) (t : ℝ) := ∫ q, f (t,q) ∂volume

def gridMarginal (f : ℝ×ℝ → ℝ) (n : ℕ) (t : ℝ) := rawGridMarginal f n t/meshMass f n

theorem rawGridMarginal_measurable (f : ℝ×ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Measurable (rawGridMarginal f n) :=
  (hf.measurable.comp (meshPoint_measurable n)).stronglyMeasurable.integral_prod_right'.measurable

theorem compactMarginal_measurable (f : ℝ×ℝ → ℝ) (hf : Continuous f) :
    Measurable (compactMarginal f) := hf.measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem gridMarginal_measurable (f : ℝ×ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    Measurable (gridMarginal f n) := (rawGridMarginal_measurable f hf n).div_const _

/-- Convergence on each compact fiber. -/
theorem rawGridMarginal_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (t : ℝ) :
    Tendsto (fun n => rawGridMarginal f n t) atTop (𝓝 (compactMarginal f t)) := by
  obtain ⟨R,C,hR,hC,hfbound,hbound⟩ := compact_grid_common_bound f hf hc
  apply tendsto_integral_of_dominated_convergence ((scalarBall R).indicator (fun _ => C))
  · intro n
    exact ((hf.measurable.comp (meshPoint_measurable n)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact (integrableOn_const (C := C) (isCompact_closedBall (0 : ℝ) R).measure_ne_top).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  · intro n
    exact Eventually.of_forall (fun q => (hbound n (t,q)).trans (prod_ball_indicator_snd R C hC t q))
  · exact Eventually.of_forall (fun q => meshSample_tendsto f hf (t,q))

theorem gridMarginal_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hmass : ∫ z, f z ∂volume.prod volume = 1) (t : ℝ) :
    Tendsto (fun n => gridMarginal f n t) atTop (𝓝 (compactMarginal f t)) := by
  simpa only [gridMarginal,Pi.div_def,div_one] using
    (rawGridMarginal_tendsto f hf hc t).div (meshMass_tendsto f hf hc hmass)
      (by norm_num : (1 : ℝ) ≠ 0)

/-- Marginal entropy convergence of normalized grid-step laws. -/
theorem gridMarginal_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => densityEntropy (gridMarginal f n) volume) atTop
      (𝓝 (densityEntropy (compactMarginal f) volume)) := by
  obtain ⟨R,C,hR,hC,hfbound,hbound⟩ := compact_grid_common_bound f hf hc
  let D : ℝ := volume.real (scalarBall R)*C
  have hD : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg hC
  have hZ := meshMass_tendsto f hf hc hmass
  have hZe := hZ.eventually (eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1))
  apply boundedSupport_entropy_tendsto volume (scalarBall R)
    Metric.isClosed_closedBall.measurableSet (isCompact_closedBall (0 : ℝ) R).measure_ne_top
    (2*D) (by positivity) (gridMarginal f) (compactMarginal f)
  · exact gridMarginal_measurable f hf
  · refine hZe.mono (fun n hn t => ?_)
    have hn0 : 0 < meshMass f n := by linarith
    have hnp : 0 ≤ rawGridMarginal f n t := integral_nonneg (fun _ => hp _)
    constructor
    · exact div_nonneg hnp hn0.le
    · have hb := bounded_fiber_integral_bound (meshSample f n)
        (hf.measurable.comp (meshPoint_measurable n)) R C hC (hbound n) t
      change ‖rawGridMarginal f n t‖ ≤ _ at hb
      rw [Real.norm_of_nonneg hnp] at hb
      change rawGridMarginal f n t/meshMass f n ≤ _
      apply (div_le_iff₀ hn0).mpr
      by_cases ht : t ∈ scalarBall R
      · rw [Set.indicator_of_mem ht] at hb ⊢
        change rawGridMarginal f n t ≤ 2*D*meshMass f n
        change rawGridMarginal f n t ≤ D at hb
        nlinarith
      · rw [Set.indicator_of_notMem ht] at hb ⊢
        simpa only [zero_mul] using hb
  · exact Eventually.of_forall (gridMarginal_tendsto f hf hc hmass)

/-- Identification of the projected grid law. -/
theorem gridMarginal_projection_law (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    (meshLaw f n).map Prod.fst = volume.withDensity (fun t => ENNReal.ofReal (gridMarginal f n t)) := by
  obtain ⟨R,C,hR,hC,hb⟩ := meshSample_common_bound f hf hc
  have he (t : ℝ) : (∫ q, normalizedMesh f n (t,q) ∂volume) = gridMarginal f n t := by
    unfold normalizedMesh gridMarginal rawGridMarginal
    rw [integral_div]
  rw [meshLaw,map_fst_withDensity_real (normalizedMesh f n)
    ((hf.measurable.comp (meshPoint_measurable n)).div_const _) (normalizedMesh_nonneg f hp n)
    (fun t => (bounded_fiber_integrable (meshSample f n)
      (hf.measurable.comp (meshPoint_measurable n)) R C hC (hb n) t).div_const _)]
  simp_rw [he]

theorem compactMarginal_projection_law (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) :
    ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map Prod.fst =
      volume.withDensity (fun t => ENNReal.ofReal (compactMarginal f t)) := by
  obtain ⟨R,C,hR,hC,hb,_⟩ := compact_grid_common_bound f hf hc
  exact map_fst_withDensity_real f hf.measurable hp (bounded_fiber_integrable f hf.measurable R C hC hb)

theorem gridMarginal_projection_measure_entropy (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => measureEntropy ((meshLaw f n).map Prod.fst) volume) atTop
      (𝓝 (measureEntropy (((volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (f z))).map Prod.fst) volume)) := by
  have hmpos (n : ℕ) (t : ℝ) : 0 ≤ gridMarginal f n t :=
    div_nonneg (integral_nonneg (fun _ => hp _)) (integral_nonneg (fun _ => hp _))
  have hfpos (t : ℝ) : 0 ≤ compactMarginal f t := integral_nonneg (fun _ => hp _)
  simp_rw [gridMarginal_projection_law f hf hc hp,
    measureEntropy_withDensity volume _ (gridMarginal_measurable f hf _) (hmpos _)]
  rw [compactMarginal_projection_law f hf hc hp,
    measureEntropy_withDensity volume _ (compactMarginal_measurable f hf) hfpos]
  exact gridMarginal_entropy_tendsto f hf hc hp hmass

/-- Measurable nonnegative densities bounded on a finite support have integrable entropy. -/
theorem boundedSupport_entropy_integrable {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (s : Set α) (hs : MeasurableSet s) (hfinite : ν s ≠ ⊤)
    (C : ℝ) (F : α → ℝ) (hm : Measurable F) (hp : ∀ x, 0 ≤ F x)
    (hb : ∀ x, F x ≤ s.indicator (fun _ => C) x) :
    Integrable (fun x => Real.negMulLog (F x)) ν := by
  obtain ⟨K,hK⟩ := relative_entropy_bound C
  apply ((integrableOn_const (C := K) hfinite).integrable_indicator hs).mono'
    (Real.continuous_negMulLog.measurable.comp hm).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact hK (F x) ⟨hp x,by simpa only [Set.indicator_of_mem hx] using hb x⟩
    · have hz : F x = 0 := le_antisymm
        (by simpa only [Set.indicator_of_notMem hx] using hb x) (hp x)
      simp only [Function.comp_def,hz,Real.negMulLog_zero,norm_zero,Set.indicator_of_notMem hx,le_refl])

/-- A compact joint density gives an entropy-integrable first marginal. -/
theorem compactMarginal_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) :
    Integrable (fun t => Real.negMulLog (compactMarginal f t)) volume := by
  obtain ⟨R,C,hR,hC,hb,_⟩ := compact_grid_common_bound f hf hc
  have hpos (t : ℝ) : 0 ≤ compactMarginal f t := integral_nonneg (fun _ => hp _)
  apply boundedSupport_entropy_integrable volume (scalarBall R)
    Metric.isClosed_closedBall.measurableSet (isCompact_closedBall (0 : ℝ) R).measure_ne_top
    (volume.real (scalarBall R)*C) (compactMarginal f) (compactMarginal_measurable f hf) hpos
  intro t
  have hh := bounded_fiber_integral_bound f hf.measurable R C hC hb t
  change ‖compactMarginal f t‖ ≤ _ at hh
  rwa [Real.norm_of_nonneg (hpos t)] at hh

/-- Entropy integrability of every projected normalized grid law, including exceptional zero-mass grids. -/
theorem gridMarginal_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    Integrable (fun t => Real.negMulLog (gridMarginal f n t)) volume := by
  obtain ⟨R,C,hR,hC,hb⟩ := meshSample_common_bound f hf hc
  let D : ℝ := volume.real (scalarBall R)*C
  have hpos (t : ℝ) : 0 ≤ gridMarginal f n t :=
    div_nonneg (integral_nonneg (fun _ => hp _)) (integral_nonneg (fun _ => hp _))
  apply boundedSupport_entropy_integrable volume (scalarBall R)
    Metric.isClosed_closedBall.measurableSet (isCompact_closedBall (0 : ℝ) R).measure_ne_top
    (D/meshMass f n) (gridMarginal f n) (gridMarginal_measurable f hf n) hpos
  intro t
  have hpraw : 0 ≤ rawGridMarginal f n t := integral_nonneg (fun _ => hp _)
  have hh := bounded_fiber_integral_bound (meshSample f n)
    (hf.measurable.comp (meshPoint_measurable n)) R C hC (hb n) t
  change ‖rawGridMarginal f n t‖ ≤ _ at hh
  rw [Real.norm_of_nonneg hpraw] at hh
  have hZpos : 0 ≤ meshMass f n := integral_nonneg (fun _ => hp _)
  have hd := div_le_div_of_nonneg_right hh hZpos
  change rawGridMarginal f n t/meshMass f n ≤ _
  by_cases ht : t ∈ scalarBall R
  · rw [Set.indicator_of_mem ht] at hd ⊢
    exact hd
  · rw [Set.indicator_of_notMem ht] at hd ⊢
    simpa only [zero_div] using hd

/-- All-index intrinsic entropy integrability of the first marginal laws. -/
theorem gridMarginal_projection_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    entropyIntegrable ((meshLaw f n).map Prod.fst) volume := by
  rw [gridMarginal_projection_law f hf hc hp]
  exact entropyIntegrable_withDensity volume _ (gridMarginal_measurable f hf n)
    (fun t => div_nonneg (integral_nonneg (fun _ => hp _)) (integral_nonneg (fun _ => hp _)))
    (gridMarginal_entropy_integrable f hf hc hp n)

theorem compactMarginal_projection_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) :
    entropyIntegrable (((volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (f z))).map Prod.fst) volume := by
  rw [compactMarginal_projection_law f hf hc hp]
  exact entropyIntegrable_withDensity volume _ (compactMarginal_measurable f hf)
    (fun t => integral_nonneg (fun _ => hp _)) (compactMarginal_entropy_integrable f hf hc hp)

end SumDifference.LatticeMesh
