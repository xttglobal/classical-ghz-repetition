/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.LatticeEntropy
import SumDifference.LatticeMarginals

/-! Exact scalar cell masses and the one-dimensional Shannon entropy limit
for the same finite integer pair laws used in the joint entropy limit. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators Classical
namespace SumDifference.LatticeMesh
open Foundations.Entropy SumDifference.GaussianEntropy

def scalarIndex (n : ℕ) (t : ℝ) : ℤ := Int.floor (((n : ℝ)+1)*t)
def scalarCell (n : ℕ) (k : ℤ) : Set ℝ := scalarIndex n ⁻¹' {k}

theorem scalarIndex_measurable (n : ℕ) : Measurable (scalarIndex n) := by
  unfold scalarIndex
  fun_prop

theorem scalarCell_eq (n : ℕ) (k : ℤ) : scalarCell n k =
    Set.Ico ((k : ℝ)/((n : ℝ)+1)) (((k : ℝ)+1)/((n : ℝ)+1)) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  ext t
  simp only [scalarCell,Set.mem_preimage,Set.mem_singleton_iff,scalarIndex,
    Int.floor_eq_iff,Set.mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn,mul_comm]

theorem scalarCell_measurable (n : ℕ) (k : ℤ) : MeasurableSet (scalarCell n k) :=
  (scalarIndex_measurable n) (measurableSet_singleton k)

theorem scalarCell_volume (n : ℕ) (k : ℤ) :
    volume (scalarCell n k) = ENNReal.ofReal (((n : ℝ)+1)⁻¹) := by
  rw [scalarCell_eq,Real.volume_Ico]
  congr 1
  ring

theorem scalarCells_disjoint (n : ℕ) : Pairwise (fun i j => Disjoint (scalarCell n i) (scalarCell n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  have h1 : scalarIndex n t = i := hi
  have h2 : scalarIndex n t = j := hj
  exact hij (h1.symm.trans h2)

theorem scalarCells_cover (n : ℕ) : (⋃ k : ℤ, scalarCell n k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  exact Set.mem_iUnion.mpr ⟨scalarIndex n t,rfl⟩

theorem meshScalar_on_scalarCell (n : ℕ) (k : ℤ) {t : ℝ} (ht : t ∈ scalarCell n k) :
    meshScalar n t = (k : ℝ)/((n : ℝ)+1) := by
  have hi : scalarIndex n t = k := ht
  change (Int.floor (((n : ℝ)+1)*t) : ℝ)/((n : ℝ)+1) = _
  rw [show Int.floor (((n : ℝ)+1)*t) = k from hi]

def gridColumn (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ) :=
  (∫ q, f ((k : ℝ)/((n : ℝ)+1),meshScalar n q) ∂volume)/meshMass f n

theorem gridMarginal_on_scalarCell (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ) {t : ℝ}
    (ht : t ∈ scalarCell n k) : gridMarginal f n t = gridColumn f n k := by
  unfold gridMarginal rawGridMarginal gridColumn meshSample meshPoint
  simp only [meshScalar_on_scalarCell n k ht]

theorem normalizedMesh_cell_integral (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ×ℤ) :
    ∫ z in meshCell n k, normalizedMesh f n z ∂volume.prod volume = latticeAtom f n k := by
  unfold normalizedMesh
  rw [integral_div,meshSample_cell_integral]
  rfl

/-- The floor image of the grid density law is precisely the finite sample PMF. -/
theorem latticeLaw_floor_measure (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    (meshLaw f n).map (meshIndex n) = (latticeLaw f hf hc hp n hZ).toPMF.toMeasure := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (meshIndex_measurable n) (measurableSet_singleton k)]
  change (meshLaw f n) (meshCell n k) = _
  rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),meshLaw,
    withDensity_apply _ (meshCell_measurable n k),
    ← ofReal_integral_eq_lintegral_ofReal (normalizedMesh_integrable f hf hc n).integrableOn
      (Eventually.of_forall (normalizedMesh_nonneg f hp n)),normalizedMesh_cell_integral,
    ← latticeLaw_mass f hf hc hp n hZ k]
  exact ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)

/-- The same identification for the scalar floor image of the first marginal. -/
theorem latticeLaw_fst_floor_measure (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    ((FiniteLaw.fst (latticeLaw f hf hc hp n hZ)).toPMF.toMeasure) =
      ((meshLaw f n).map Prod.fst).map (scalarIndex n) := by
  change ((latticeLaw f hf hc hp n hZ).toPMF.map Prod.fst).toMeasure = _
  rw [← PMF.toMeasure_map Prod.fst _ measurable_fst,← latticeLaw_floor_measure f hf hc hp n hZ,
    Measure.map_map measurable_fst (meshIndex_measurable n),
    Measure.map_map (scalarIndex_measurable n) measurable_fst]
  congr 1

theorem gridMarginal_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    Integrable (gridMarginal f n) volume := by
  obtain ⟨R,C,hR,hC,hb⟩ := meshSample_common_bound f hf hc
  let D : ℝ := volume.real (scalarBall R)*C
  have hpos (t : ℝ) : 0 ≤ gridMarginal f n t :=
    div_nonneg (integral_nonneg (fun _ => hp _)) (integral_nonneg (fun _ => hp _))
  apply ((integrableOn_const (C := D/meshMass f n)
    (isCompact_closedBall (0 : ℝ) R).measure_ne_top).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).mono' (gridMarginal_measurable f hf n).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    rw [Real.norm_of_nonneg (hpos t)]
    have hpraw : 0 ≤ rawGridMarginal f n t := integral_nonneg (fun _ => hp _)
    have hh := bounded_fiber_integral_bound (meshSample f n)
      (hf.measurable.comp (meshPoint_measurable n)) R C hC (hb n) t
    change ‖rawGridMarginal f n t‖ ≤ _ at hh
    rw [Real.norm_of_nonneg hpraw] at hh
    have hZpos : 0 ≤ meshMass f n := integral_nonneg (fun _ => hp _)
    have hd := div_le_div_of_nonneg_right hh hZpos
    change rawGridMarginal f n t/meshMass f n ≤ (scalarBall R).indicator (fun _ => D/meshMass f n) t
    by_cases ht : t ∈ scalarBall R
    · rw [Set.indicator_of_mem ht] at hd ⊢
      exact hd
    · rw [Set.indicator_of_notMem ht] at hd ⊢
      simpa only [zero_div] using hd)

theorem gridColumn_nonneg (f : ℝ×ℝ → ℝ) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (k : ℤ) :
    0 ≤ gridColumn f n k :=
  div_nonneg (integral_nonneg (fun _ => hp _)) (integral_nonneg (fun _ => hp _))

theorem gridMarginal_cell_integral (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ) :
    ∫ t in scalarCell n k, gridMarginal f n t ∂volume = ((n : ℝ)+1)⁻¹*gridColumn f n k := by
  have he : Set.EqOn (gridMarginal f n) (fun _ => gridColumn f n k) (scalarCell n k) := by
    intro t ht
    dsimp only
    exact gridMarginal_on_scalarCell f n k ht
  rw [setIntegral_congr_fun (scalarCell_measurable n k) he,setIntegral_const,
    Measure.real,scalarCell_volume,ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n : ℝ)+1)⁻¹),smul_eq_mul]

theorem gridMarginal_entropy_cell_integral (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ) :
    ∫ t in scalarCell n k, Real.negMulLog (gridMarginal f n t) ∂volume =
      ((n : ℝ)+1)⁻¹*Real.negMulLog (gridColumn f n k) := by
  have he : Set.EqOn (fun t => Real.negMulLog (gridMarginal f n t))
      (fun _ => Real.negMulLog (gridColumn f n k)) (scalarCell n k) := by
    intro t ht
    dsimp only
    rw [gridMarginal_on_scalarCell f n k ht]
  rw [setIntegral_congr_fun (scalarCell_measurable n k) he,setIntegral_const,
    Measure.real,scalarCell_volume,ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n : ℝ)+1)⁻¹),smul_eq_mul]

/-- Exact discrete first-marginal masses are the integrals on scalar grid cells. -/
theorem latticeLaw_fst_mass (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) (k : ℤ) :
    (FiniteLaw.fst (latticeLaw f hf hc hp n hZ)).mass k = ((n : ℝ)+1)⁻¹*gridColumn f n k := by
  have hlaw := latticeLaw_fst_floor_measure f hf hc hp n hZ
  have hx := congrArg (fun μ : Measure ℤ => μ {k}) hlaw
  rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    Measure.map_apply (scalarIndex_measurable n) (measurableSet_singleton k)] at hx
  change (FiniteLaw.fst (latticeLaw f hf hc hp n hZ)).toPMF k =
    ((meshLaw f n).map Prod.fst) (scalarCell n k) at hx
  rw [gridMarginal_projection_law f hf hc hp n,withDensity_apply _ (scalarCell_measurable n k),
    ← ofReal_integral_eq_lintegral_ofReal (gridMarginal_integrable f hf hc hp n).integrableOn
      (Eventually.of_forall (fun t => div_nonneg (integral_nonneg (fun _ => hp _))
        (integral_nonneg (fun _ => hp _)))),gridMarginal_cell_integral] at hx
  rw [FiniteLaw.mass,hx,ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (gridColumn_nonneg f hp n k))]

/-- The scalar entropy integral is the sum of its exact cell contributions. -/
theorem gridMarginal_entropy_hasSum (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    HasSum (fun k : ℤ => ((n : ℝ)+1)⁻¹*Real.negMulLog (gridColumn f n k))
      (densityEntropy (gridMarginal f n) volume) := by
  have hi : IntegrableOn (fun t => Real.negMulLog (gridMarginal f n t))
      (⋃ k : ℤ,scalarCell n k) volume := by
    rw [scalarCells_cover,integrableOn_univ]
    exact gridMarginal_entropy_integrable f hf hc hp n
  have hh := hasSum_integral_iUnion (scalarCell_measurable n) (scalarCells_disjoint n) hi
  simpa only [scalarCells_cover,setIntegral_univ,gridMarginal_entropy_cell_integral,densityEntropy] using hh

theorem gridMarginal_entropy_eq_fst_sum (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    densityEntropy (gridMarginal f n) volume =
      ∑ k ∈ (FiniteLaw.fst (latticeLaw f hf hc hp n hZ)).support,
        ((n : ℝ)+1)⁻¹*Real.negMulLog (gridColumn f n k) := by
  rw [← (gridMarginal_entropy_hasSum f hf hc hp n).tsum_eq]
  apply tsum_eq_sum
  intro k hk
  have hz := ((FiniteLaw.fst (latticeLaw f hf hc hp n hZ)).mass_eq_zero k).mpr hk
  rw [latticeLaw_fst_mass] at hz
  have hw : ((n : ℝ)+1)⁻¹ ≠ 0 := by positivity
  have hcol : gridColumn f n k = 0 := (mul_eq_zero.mp hz).resolve_left hw
  rw [hcol,Real.negMulLog_zero,mul_zero]

/-- The one-dimensional Shannon/density identity for the same integer pair law. -/
theorem latticeLaw_fst_entropy_identity (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    entropy (FiniteLaw.fst (latticeLaw f hf hc hp n hZ))-Real.log ((n : ℝ)+1) =
      densityEntropy (gridMarginal f n) volume := by
  let W : ℝ := ((n : ℝ)+1)⁻¹
  have hpoint (k : ℤ) : Real.negMulLog ((FiniteLaw.fst (latticeLaw f hf hc hp n hZ)).mass k) =
      W*Real.negMulLog (gridColumn f n k)-
        (FiniteLaw.fst (latticeLaw f hf hc hp n hZ)).mass k*Real.log W := by
    simp only [latticeLaw_fst_mass]
    change Real.negMulLog (W*gridColumn f n k) = _
    rw [Real.negMulLog_mul]
    unfold Real.negMulLog
    ring
  have he : entropy (FiniteLaw.fst (latticeLaw f hf hc hp n hZ)) =
      densityEntropy (gridMarginal f n) volume-Real.log W := by
    rw [entropy]
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,FiniteLaw.sum_mass,one_mul,
      ← gridMarginal_entropy_eq_fst_sum f hf hc hp n hZ]
  have hlog : Real.log W = -Real.log ((n : ℝ)+1) := Real.log_inv _
  rw [he,hlog]
  ring

theorem gridMarginal_projection_entropy_eq (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) :
    measureEntropy ((meshLaw f n).map Prod.fst) volume = densityEntropy (gridMarginal f n) volume := by
  rw [gridMarginal_projection_law f hf hc hp n]
  exact measureEntropy_withDensity volume _ (gridMarginal_measurable f hf n)
    (fun t => div_nonneg (integral_nonneg (fun _ => hp _)) (integral_nonneg (fun _ => hp _)))

/-- First-coordinate Shannon entropy convergence for the constructed pair-law sequence. -/
theorem lattice_fst_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => entropy (FiniteLaw.fst (latticeLawTotal f hf hc hp n))-Real.log ((n : ℝ)+1)) atTop
      (𝓝 (measureEntropy (((volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (f z))).map Prod.fst) volume)) := by
  have he : ∀ᶠ n in atTop, meshMass f n ≠ 0 :=
    ((meshMass_tendsto f hf hc hmass).eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ hn => hn.ne')
  apply (gridMarginal_projection_measure_entropy f hf hc hp hmass).congr'
  refine he.mono (fun n hn => ?_)
  simp only [latticeLawTotal,dif_pos hn,latticeLaw_fst_entropy_identity]
  exact gridMarginal_projection_entropy_eq f hf hc hp n

theorem lattice_fst_entropy_nat_scale (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun N => entropy (FiniteLaw.fst (integerMeshLaw f hf hc hp N))-Real.log (N : ℝ)) atTop
      (𝓝 (measureEntropy (((volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (f z))).map Prod.fst) volume)) := by
  have ht := (lattice_fst_entropy_tendsto f hf hc hp hmass).comp (tendsto_sub_atTop_nat 1)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hcast : ((N-1 : ℕ) : ℝ)+1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  simp only [Function.comp_def,integerMeshLaw,hcast]

end SumDifference.LatticeMesh
