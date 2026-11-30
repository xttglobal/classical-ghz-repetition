/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EntropyConvergence

/-! Floor-grid sampling: exact half-open cells and area, common compact
envelopes, mass convergence, and normalized intrinsic entropy convergence.
The finite Shannon identities and primitive-row projected lattice limits are
proved from these foundations in `LatticeEntropy` and `LatticePrimitive`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SumDifference.LatticeMesh

def meshScalar (n : ℕ) (x : ℝ) : ℝ := (Int.floor (((n : ℝ)+1)*x) : ℝ)/((n : ℝ)+1)
def meshPoint (n : ℕ) (z : ℝ×ℝ) : ℝ×ℝ := (meshScalar n z.1, meshScalar n z.2)
def meshSample (f : ℝ×ℝ → ℝ) (n : ℕ) (z : ℝ×ℝ) := f (meshPoint n z)

theorem meshScalar_error (n : ℕ) (x : ℝ) :
    0 ≤ x-meshScalar n x ∧ x-meshScalar n x ≤ ((n : ℝ)+1)⁻¹ := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have h1 := Int.floor_le (((n : ℝ)+1)*x)
  have h2 := Int.lt_floor_add_one (((n : ℝ)+1)*x)
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hn).mpr (by simpa [meshScalar,mul_comm] using h1)
  · change x-(Int.floor (((n : ℝ)+1)*x) : ℝ)/((n : ℝ)+1) ≤ ((n : ℝ)+1)⁻¹
    apply (mul_le_mul_iff_of_pos_right hn).mp
    rw [mul_comm ((n : ℝ)+1) x] at h2
    field_simp
    linarith

theorem meshScalar_tendsto (x : ℝ) : Tendsto (fun n => meshScalar n x) atTop (𝓝 x) := by
  have he : Tendsto (fun n : ℕ => x-meshScalar n x) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (meshScalar_error n x).1) (fun n => (meshScalar_error n x).2)
    have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
          (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp hN
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x := x)).sub he

theorem meshPoint_tendsto (z : ℝ×ℝ) : Tendsto (fun n => meshPoint n z) atTop (𝓝 z) :=
  (meshScalar_tendsto z.1).prodMk_nhds (meshScalar_tendsto z.2)

theorem meshPoint_measurable (n : ℕ) : Measurable (meshPoint n) := by
  apply Measurable.prodMk
  all_goals unfold meshScalar; fun_prop

theorem meshPoint_error (n : ℕ) (z : ℝ×ℝ) : ‖z-meshPoint n z‖ ≤ 1 := by
  have hn : ((n : ℝ)+1)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖z.1-meshScalar n z.1‖ ≤ 1
    rw [Real.norm_of_nonneg (meshScalar_error n z.1).1]
    exact (meshScalar_error n z.1).2.trans hn
  · change ‖z.2-meshScalar n z.2‖ ≤ 1
    rw [Real.norm_of_nonneg (meshScalar_error n z.2).1]
    exact (meshScalar_error n z.2).2.trans hn

theorem meshSample_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f) (z : ℝ×ℝ) :
    Tendsto (fun n => meshSample f n z) atTop (𝓝 (f z)) :=
  hf.continuousAt.tendsto.comp (meshPoint_tendsto z)

/-- The integer index of the half-open raster cell. -/
def meshIndex (n : ℕ) (z : ℝ×ℝ) : ℤ×ℤ :=
  (Int.floor (((n : ℝ)+1)*z.1),Int.floor (((n : ℝ)+1)*z.2))

def meshCell (n : ℕ) (k : ℤ×ℤ) : Set (ℝ×ℝ) :=
  meshIndex n ⁻¹' {k}

theorem meshIndex_measurable (n : ℕ) : Measurable (meshIndex n) := by
  unfold meshIndex
  fun_prop

/-- Every fiber is precisely the product of two half-open grid intervals. -/
theorem meshCell_eq (n : ℕ) (k : ℤ×ℤ) :
    meshCell n k = Set.Ico ((k.1 : ℝ)/((n : ℝ)+1)) (((k.1 : ℝ)+1)/((n : ℝ)+1)) ×ˢ
      Set.Ico ((k.2 : ℝ)/((n : ℝ)+1)) (((k.2 : ℝ)+1)/((n : ℝ)+1)) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  rcases k with ⟨i,j⟩
  ext z
  simp only [meshCell,Set.mem_preimage,Set.mem_singleton_iff,meshIndex,Prod.mk.injEq,
    Int.floor_eq_iff,Set.mem_prod,Set.mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn,mul_comm]

theorem meshCell_measurable (n : ℕ) (k : ℤ×ℤ) : MeasurableSet (meshCell n k) :=
  (meshIndex_measurable n) (measurableSet_singleton k)

/-- The exact area is reciprocal mesh size squared, independent of the cell index. -/
theorem meshCell_volume (n : ℕ) (k : ℤ×ℤ) :
    (volume.prod volume) (meshCell n k) = ENNReal.ofReal (((n : ℝ)+1)⁻¹)^2 := by
  rw [meshCell_eq,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]
  have he (t : ℝ) : (t+1)/((n : ℝ)+1)-t/((n : ℝ)+1) = ((n : ℝ)+1)⁻¹ := by ring
  rw [he,he,pow_two]

theorem meshPoint_on_cell (n : ℕ) (k : ℤ×ℤ) {z : ℝ×ℝ} (hz : z ∈ meshCell n k) :
    meshPoint n z = ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1)) := by
  have hi : meshIndex n z = k := hz
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  simp only [meshIndex] at h1 h2
  simp only [meshPoint,meshScalar,h1,h2]

theorem meshSample_on_cell (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ×ℤ) {z : ℝ×ℝ}
    (hz : z ∈ meshCell n k) :
    meshSample f n z = f ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1)) := by
  unfold meshSample
  rw [meshPoint_on_cell n k hz]

/-- All grids have support in one compact ball, with a common absolute bound. -/
theorem meshSample_common_bound (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
      (∀ n z, ‖meshSample f n z‖ ≤
        (Metric.closedBall (0 : ℝ×ℝ) R).indicator (fun _ => C) z) := by
  obtain ⟨R,hR,hRs⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  refine ⟨R+1,C,by linarith,(norm_nonneg (f 0)).trans (hC 0),?_⟩
  intro n z
  by_cases hz : z ∈ Metric.closedBall (0 : ℝ×ℝ) (R+1)
  · rw [Set.indicator_of_mem hz]
    exact hC _
  · rw [Set.indicator_of_notMem hz]
    have hm : meshPoint n z ∉ tsupport f := by
      intro hm
      apply hz
      rw [Metric.mem_closedBall,dist_zero_right]
      calc
        ‖z‖ = ‖(z-meshPoint n z)+meshPoint n z‖ := by rw [sub_add_cancel]
        _ ≤ ‖z-meshPoint n z‖+‖meshPoint n z‖ := norm_add_le _ _
        _ ≤ 1+R := add_le_add (meshPoint_error n z) (hRs _ hm)
        _ = R+1 := by ring
    change ‖f (meshPoint n z)‖ ≤ 0
    rw [image_eq_zero_of_notMem_tsupport hm,norm_zero]

/-- Convergence of the grid-step integrals. -/
theorem meshSample_integral_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ z, meshSample f n z ∂volume.prod volume) atTop
      (𝓝 (∫ z, f z ∂volume.prod volume)) := by
  obtain ⟨R,C,hR,hC,hbound⟩ := meshSample_common_bound f hf hc
  apply tendsto_integral_of_dominated_convergence
    ((Metric.closedBall (0 : ℝ×ℝ) R).indicator (fun _ => C))
  · intro n
    exact (hf.measurable.comp (meshPoint_measurable n)).aestronglyMeasurable
  · exact (integrableOn_const (isCompact_closedBall (0 : ℝ×ℝ) R).measure_ne_top).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  · intro n
    exact Eventually.of_forall (hbound n)
  · exact Eventually.of_forall (meshSample_tendsto f hf)

/-- The entropy integrals of unnormalized grid samples also converge, including zeros. -/
theorem meshSample_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ z, Real.negMulLog (meshSample f n z) ∂volume.prod volume) atTop
      (𝓝 (∫ z, Real.negMulLog (f z) ∂volume.prod volume)) :=
  meshSample_integral_tendsto (fun z => Real.negMulLog (f z))
    (Real.continuous_negMulLog.comp hf) (hc.comp_left Real.negMulLog_zero)

theorem meshSample_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (meshSample f n) (volume.prod volume) := by
  obtain ⟨R,C,hR,hC,hbound⟩ := meshSample_common_bound f hf hc
  apply ((integrableOn_const (C := C) (isCompact_closedBall (0 : ℝ×ℝ) R).measure_ne_top).integrable_indicator
    Metric.isClosed_closedBall.measurableSet).mono'
  · exact (hf.measurable.comp (meshPoint_measurable n)).aestronglyMeasurable
  · exact Eventually.of_forall (hbound n)

theorem meshSample_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (fun z => Real.negMulLog (meshSample f n z)) (volume.prod volume) :=
  meshSample_integrable (fun z => Real.negMulLog (f z))
    (Real.continuous_negMulLog.comp hf) (hc.comp_left Real.negMulLog_zero) n

/-- Entropy dominated convergence on a common finite-measure support. -/
theorem boundedSupport_entropy_tendsto {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (s : Set α) (hs : MeasurableSet s) (hfinite : ν s ≠ ⊤)
    (C : ℝ) (hC : 0 ≤ C) (F : ℕ → α → ℝ) (f : α → ℝ)
    (hm : ∀ n, Measurable (F n))
    (hb : ∀ᶠ n in atTop, ∀ x, 0 ≤ F n x ∧ F n x ≤ s.indicator (fun _ => C) x)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, Real.negMulLog (F n x) ∂ν) atTop
      (𝓝 (∫ x, Real.negMulLog (f x) ∂ν)) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) C)).bddAbove_image
    Real.continuous_negMulLog.norm.continuousOn
  have hK0 : 0 ≤ K := by
    simpa only [Real.negMulLog_zero,norm_zero] using hK
      (Set.mem_image_of_mem (fun t => ‖Real.negMulLog t‖) (show (0 : ℝ) ∈ Set.Icc 0 C from ⟨le_rfl,hC⟩))
  apply tendsto_integral_filter_of_dominated_convergence (s.indicator (fun _ => K))
  · exact Eventually.of_forall (fun n =>
      (Real.continuous_negMulLog.measurable.comp (hm n)).aestronglyMeasurable)
  · refine hb.mono (fun n hn => Eventually.of_forall (fun x => ?_))
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      apply hK
      apply Set.mem_image_of_mem
      exact ⟨(hn x).1,by simpa only [Set.indicator_of_mem hx] using (hn x).2⟩
    · have hz : F n x = 0 := le_antisymm
        (by simpa only [Set.indicator_of_notMem hx] using (hn x).2) (hn x).1
      rw [hz,Real.negMulLog_zero,norm_zero,Set.indicator_of_notMem hx]
  · exact (integrableOn_const hfinite).integrable_indicator hs
  · filter_upwards [hl] with x hx
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp hx

def meshMass (f : ℝ×ℝ → ℝ) (n : ℕ) := ∫ z, meshSample f n z ∂volume.prod volume

def normalizedMesh (f : ℝ×ℝ → ℝ) (n : ℕ) (z : ℝ×ℝ) := meshSample f n z/meshMass f n

theorem meshMass_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (meshMass f) atTop (𝓝 1) := by
  change Tendsto (fun n => ∫ z, meshSample f n z ∂volume.prod volume) atTop (𝓝 1)
  rw [← hmass]
  exact meshSample_integral_tendsto f hf hc

/-- Joint entropy convergence for the normalized grid-step densities. -/
theorem normalizedMesh_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => ∫ z, Real.negMulLog (normalizedMesh f n z) ∂volume.prod volume) atTop
      (𝓝 (∫ z, Real.negMulLog (f z) ∂volume.prod volume)) := by
  have hZ := meshMass_tendsto f hf hc hmass
  have hZe : ∀ᶠ n in atTop, (1/2 : ℝ) < meshMass f n :=
    hZ.eventually (eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1))
  obtain ⟨R,C,hR,hC,hbound⟩ := meshSample_common_bound f hf hc
  apply boundedSupport_entropy_tendsto (volume.prod volume) (Metric.closedBall (0 : ℝ×ℝ) R)
    Metric.isClosed_closedBall.measurableSet (isCompact_closedBall (0 : ℝ×ℝ) R).measure_ne_top
    (2*C) (by positivity) (normalizedMesh f) f
  · intro n
    exact (hf.measurable.comp (meshPoint_measurable n)).div_const _
  · refine hZe.mono (fun n hn z => ?_)
    have hn0 : 0 < meshMass f n := by linarith
    constructor
    · exact div_nonneg (hp _) hn0.le
    · change meshSample f n z/meshMass f n ≤ _
      apply (div_le_iff₀ hn0).mpr
      have hb := hbound n z
      rw [Real.norm_of_nonneg (show 0 ≤ meshSample f n z from hp _)] at hb
      by_cases hz : z ∈ Metric.closedBall (0 : ℝ×ℝ) R
      · rw [Set.indicator_of_mem hz] at hb ⊢
        nlinarith
      · rw [Set.indicator_of_notMem hz] at hb ⊢
        simpa using hb
  · exact Eventually.of_forall (fun z => by
      simpa only [normalizedMesh,Pi.div_def,div_one] using
        (meshSample_tendsto f hf z).div hZ (by norm_num : (1 : ℝ) ≠ 0))

theorem normalizedMesh_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (normalizedMesh f n) (volume.prod volume) :=
  (meshSample_integrable f hf hc n).div_const _

theorem normalizedMesh_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (fun z => Real.negMulLog (normalizedMesh f n z)) (volume.prod volume) := by
  simp_rw [normalizedMesh,div_eq_mul_inv,Real.negMulLog_mul]
  exact ((meshSample_entropy_integrable f hf hc n).const_mul _).add
    ((meshSample_integrable f hf hc n).mul_const _)

theorem normalizedMesh_nonneg (f : ℝ×ℝ → ℝ) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (z : ℝ×ℝ) :
    0 ≤ normalizedMesh f n z :=
  div_nonneg (hp _) (integral_nonneg (fun _ => hp _))

theorem normalizedMesh_mass_one (f : ℝ×ℝ → ℝ) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    ∫ z, normalizedMesh f n z ∂volume.prod volume = 1 := by
  unfold normalizedMesh
  rw [integral_div]
  exact div_self hZ

def meshLaw (f : ℝ×ℝ → ℝ) (n : ℕ) : Measure (ℝ×ℝ) :=
  (volume.prod volume).withDensity (fun z => ENNReal.ofReal (normalizedMesh f n z))

theorem meshLaw_probability (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    IsProbabilityMeasure (meshLaw f n) := by
  apply isProbabilityMeasure_iff.mpr
  rw [meshLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (normalizedMesh_integrable f hf hc n)
      (Eventually.of_forall (normalizedMesh_nonneg f hp n)),normalizedMesh_mass_one f n hZ]
  norm_num

theorem meshLaw_eventually_probability (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (meshLaw f n) :=
  ((meshMass_tendsto f hf hc hmass).eventually
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).mono
      (fun n hn => meshLaw_probability f hf hc hp n hn.ne')

open SumDifference.GaussianEntropy

theorem meshLaw_measure_entropy (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    measureEntropy (meshLaw f n) (volume.prod volume) =
      densityEntropy (normalizedMesh f n) (volume.prod volume) :=
  measureEntropy_withDensity _ _ ((hf.measurable.comp (meshPoint_measurable n)).div_const _)
    (normalizedMesh_nonneg f hp n)

theorem meshLaw_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    entropyIntegrable (meshLaw f n) (volume.prod volume) :=
  entropyIntegrable_withDensity _ _ ((hf.measurable.comp (meshPoint_measurable n)).div_const _)
    (normalizedMesh_nonneg f hp n) (normalizedMesh_entropy_integrable f hf hc n)

/-- Intrinsic entropy convergence for normalized raster probability laws. -/
theorem meshLaw_measure_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => measureEntropy (meshLaw f n) (volume.prod volume)) atTop
      (𝓝 (measureEntropy ((volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (f z))) (volume.prod volume))) := by
  simp_rw [meshLaw_measure_entropy f hf hp]
  rw [measureEntropy_withDensity _ _ hf.measurable hp]
  exact normalizedMesh_entropy_tendsto f hf hc hp hmass

/-- An initial shift gives probability laws at every index; both entropy
integrability and intrinsic entropy convergence are proved for this sequence. -/
theorem meshLaw_probability_entropy_sequence (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    ∃ N₀ : ℕ, (∀ n, IsProbabilityMeasure (meshLaw f (n+N₀)) ∧
      entropyIntegrable (meshLaw f (n+N₀)) (volume.prod volume)) ∧
      Tendsto (fun n => measureEntropy (meshLaw f (n+N₀)) (volume.prod volume)) atTop
        (𝓝 (measureEntropy ((volume.prod volume).withDensity
          (fun z => ENNReal.ofReal (f z))) (volume.prod volume))) := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (meshLaw_eventually_probability f hf hc hp hmass)
  refine ⟨N₀,fun n => ⟨hN₀ (n+N₀) (Nat.le_add_left _ _),
    meshLaw_entropy_integrable f hf hc hp (n+N₀)⟩,?_⟩
  exact (meshLaw_measure_entropy_tendsto f hf hc hp hmass).comp (tendsto_add_atTop_nat N₀)


theorem meshCells_disjoint (n : ℕ) : Pairwise (fun i j => Disjoint (meshCell n i) (meshCell n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  have h1 : meshIndex n z = i := hi
  have h2 : meshIndex n z = j := hj
  exact hij (h1.symm.trans h2)

theorem meshCells_cover (n : ℕ) : (⋃ k : ℤ×ℤ, meshCell n k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  exact Set.mem_iUnion.mpr ⟨meshIndex n z,rfl⟩

theorem meshSample_cell_integral (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ×ℤ) :
    ∫ z in meshCell n k, meshSample f n z ∂volume.prod volume =
      (((n : ℝ)+1)⁻¹)^2 * f ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1)) := by
  rw [setIntegral_congr_fun (meshCell_measurable n k) (fun z hz => meshSample_on_cell f n k hz),
    setIntegral_const]
  rw [Measure.real,meshCell_volume,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n : ℝ)+1)⁻¹),smul_eq_mul]

theorem meshSample_integral_hasSum (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    HasSum (fun k : ℤ×ℤ => (((n : ℝ)+1)⁻¹)^2 *
      f ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1))) (meshMass f n) := by
  have hi : IntegrableOn (meshSample f n) (⋃ k : ℤ×ℤ,meshCell n k) (volume.prod volume) := by
    rw [meshCells_cover,integrableOn_univ]
    exact meshSample_integrable f hf hc n
  have hh := hasSum_integral_iUnion (meshCell_measurable n) (meshCells_disjoint n) hi
  simpa only [meshCells_cover,setIntegral_univ,meshSample_cell_integral,meshMass] using hh

/-- The normalizer is the two-dimensional sample sum, with exact mesh area. -/
theorem meshMass_eq_lattice_sum (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    meshMass f n = (((n : ℝ)+1)⁻¹)^2 *
      ∑' k : ℤ×ℤ, f ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1)) := by
  rw [← (meshSample_integral_hasSum f hf hc n).tsum_eq,tsum_mul_left]

/-- A compact density has only finitely many nonzero lattice samples at each mesh. -/
theorem latticeSample_finite_support (f : ℝ×ℝ → ℝ) (hc : HasCompactSupport f) (n : ℕ) :
    (Function.support (fun k : ℤ×ℤ =>
      f ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1)))).Finite := by
  obtain ⟨R,hR,hRs⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  have hn : 0 < (n : ℝ)+1 := by positivity
  let B : ℤ := Int.ceil (R*((n : ℝ)+1))
  have hB : R*((n : ℝ)+1) ≤ (B : ℝ) := Int.le_ceil _
  apply ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset
  intro k hk
  have hp : ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1)) ∈ tsupport f :=
    subset_tsupport f (Function.mem_support.mp hk)
  have hN := hRs _ hp
  have hcoord (i : ℤ) (hi : |(i : ℝ)/((n : ℝ)+1)| ≤ R) : i ∈ Set.Icc (-B) B := by
    rw [abs_div,abs_of_pos hn] at hi
    have ha : |(i : ℝ)| ≤ (B : ℝ) := ((div_le_iff₀ hn).mp hi).trans hB
    have hlo : -(B : ℝ) ≤ (i : ℝ) := by linarith [neg_abs_le (i : ℝ)]
    have hhi : (i : ℝ) ≤ (B : ℝ) := (le_abs_self _).trans ha
    exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  exact ⟨hcoord k.1 ((norm_fst_le _).trans hN),hcoord k.2 ((norm_snd_le _).trans hN)⟩


end SumDifference.LatticeMesh
