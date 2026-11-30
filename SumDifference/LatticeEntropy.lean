/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.LatticeLaw
/-! The joint lattice entropy limit for finite integer sample laws.
The Shannon entropy identity is proved from exact grid-cell integrals and
normalization; the final limit concerns the Radon–Nikodym entropy of the
density law. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators Classical
namespace SumDifference.LatticeMesh
open Foundations.Entropy SumDifference.GaussianEntropy

/-- Exact entropy contribution of each half-open grid cell. -/
theorem normalizedMesh_entropy_cell_integral (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ×ℤ) :
    ∫ z in meshCell n k, Real.negMulLog (normalizedMesh f n z) ∂volume.prod volume =
      (((n : ℝ)+1)⁻¹)^2 * Real.negMulLog (latticeValues f n k/meshMass f n) := by
  have hconst : Set.EqOn (fun z => Real.negMulLog (normalizedMesh f n z))
      (fun _ => Real.negMulLog (latticeValues f n k/meshMass f n)) (meshCell n k) := by
    intro z hz
    dsimp only [normalizedMesh,latticeValues]
    rw [meshSample_on_cell f n k hz]
  rw [setIntegral_congr_fun (meshCell_measurable n k) hconst,setIntegral_const,
    Measure.real,meshCell_volume,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n : ℝ)+1)⁻¹),smul_eq_mul]

theorem normalizedMesh_entropy_hasSum (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    HasSum (fun k : ℤ×ℤ => (((n : ℝ)+1)⁻¹)^2 *
      Real.negMulLog (latticeValues f n k/meshMass f n))
      (densityEntropy (normalizedMesh f n) (volume.prod volume)) := by
  have hi : IntegrableOn (fun z => Real.negMulLog (normalizedMesh f n z))
      (⋃ k : ℤ×ℤ,meshCell n k) (volume.prod volume) := by
    rw [meshCells_cover,integrableOn_univ]
    exact normalizedMesh_entropy_integrable f hf hc n
  have hh := hasSum_integral_iUnion (meshCell_measurable n) (meshCells_disjoint n) hi
  simpa only [meshCells_cover,setIntegral_univ,normalizedMesh_entropy_cell_integral,densityEntropy] using hh

/-- The entropy integral is a finite sum over the sample support. -/
theorem normalizedMesh_entropy_eq_sum (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) :
    densityEntropy (normalizedMesh f n) (volume.prod volume) =
      ∑ k ∈ latticeSupport f hc n, (((n : ℝ)+1)⁻¹)^2 *
        Real.negMulLog (latticeValues f n k/meshMass f n) := by
  rw [← (normalizedMesh_entropy_hasSum f hf hc n).tsum_eq]
  apply tsum_eq_sum
  intro k hk
  have hz : latticeValues f n k = 0 := not_ne_iff.mp ((latticeSupport_mem f hc n k).not.mp hk)
  rw [hz,zero_div,Real.negMulLog_zero,mul_zero]

/-- The exact Shannon-versus-density entropy identity, with two grid dimensions. -/
theorem latticeLaw_entropy_identity (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    entropy (latticeLaw f hf hc hp n hZ)-2*Real.log ((n : ℝ)+1) =
      densityEntropy (normalizedMesh f n) (volume.prod volume) := by
  let A : ℝ := (((n : ℝ)+1)⁻¹)^2
  have hpoint (k : ℤ×ℤ) : Real.negMulLog (latticeAtom f n k) =
      A*Real.negMulLog (latticeValues f n k/meshMass f n)-
      latticeAtom f n k*Real.log A := by
    unfold latticeAtom
    change Real.negMulLog (A*latticeValues f n k/meshMass f n) = _
    rw [mul_div_assoc,Real.negMulLog_mul]
    unfold Real.negMulLog
    ring
  have hsum := latticeAtom_sum_one f hf hc n hZ
  have he : entropy (latticeLaw f hf hc hp n hZ) =
      densityEntropy (normalizedMesh f n) (volume.prod volume)-Real.log A := by
    rw [entropy,latticeLaw_support]
    simp_rw [latticeLaw_mass,hpoint]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hsum,one_mul,
      ← normalizedMesh_entropy_eq_sum f hf hc n]
  have hlog : Real.log A = -2*Real.log ((n : ℝ)+1) := by
    dsimp [A]
    rw [Real.log_pow,Real.log_inv]
    ring
  rw [he,hlog]
  ring

/-- At an exceptional early mesh with zero sampled mass, use a point mass. -/
def latticeLawTotal (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (n : ℕ) : FiniteLaw (ℤ×ℤ) :=
  if hZ : meshMass f n ≠ 0 then latticeLaw f hf hc hp n hZ else FiniteLaw.dirac (0,0)

/-- Joint lattice Shannon entropy converges after subtraction of the exact mesh term. -/
theorem lattice_joint_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => entropy (latticeLawTotal f hf hc hp n)-2*Real.log ((n : ℝ)+1)) atTop
      (𝓝 (densityEntropy f (volume.prod volume))) := by
  have he : ∀ᶠ n in atTop, meshMass f n ≠ 0 :=
    ((meshMass_tendsto f hf hc hmass).eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ hn => hn.ne')
  apply (normalizedMesh_entropy_tendsto f hf hc hp hmass).congr'
  refine he.mono (fun n hn => ?_)
  simp only [latticeLawTotal,dif_pos hn,latticeLaw_entropy_identity,densityEntropy]

/-- Lattice probability laws indexed by the mesh size N. -/
def integerMeshLaw (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (N : ℕ) : FiniteLaw (ℤ×ℤ) :=
  latticeLawTotal f hf hc hp (N-1)

/-- The joint limit with the subtraction of 2 log N. -/
theorem lattice_joint_entropy_nat_scale (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun N => entropy (integerMeshLaw f hf hc hp N)-2*Real.log (N : ℝ)) atTop
      (𝓝 (densityEntropy f (volume.prod volume))) := by
  have ht := (lattice_joint_entropy_tendsto f hf hc hp hmass).comp (tendsto_sub_atTop_nat 1)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hcast : ((N-1 : ℕ) : ℝ)+1 = (N : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hN
  simp only [Function.comp_def,integerMeshLaw,hcast]

/-- The same joint limit stated using the Radon–Nikodym entropy of the density law. -/
theorem lattice_joint_measure_entropy (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun N => entropy (integerMeshLaw f hf hc hp N)-2*Real.log (N : ℝ)) atTop
      (𝓝 (measureEntropy ((volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (f z))) (volume.prod volume))) := by
  rw [measureEntropy_withDensity _ _ hf.measurable hp]
  exact lattice_joint_entropy_nat_scale f hf hc hp hmass

/-- The finite sample law uses exactly the normalized density weights. -/
theorem latticeLaw_mass_normalized_samples (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (n : ℕ)
    (hZ : meshMass f n ≠ 0) (k : ℤ×ℤ) :
    (latticeLaw f hf hc hp n hZ).mass k = latticeValues f n k/∑' j, latticeValues f n j := by
  have ha : (((n : ℝ)+1)⁻¹)^2 ≠ 0 := by positivity
  rw [latticeLaw_mass,latticeAtom,meshMass_eq_lattice_sum f hf hc n]
  change (((n : ℝ)+1)⁻¹)^2*latticeValues f n k/
    ((((n : ℝ)+1)⁻¹)^2*∑' j, latticeValues f n j) = _
  exact mul_div_mul_left _ _ ha

/-- The finite integer law sequence of the primitive lattice limit, with exact sample
weights eventually and intrinsic joint entropy convergence. -/
theorem joint_lattice_entropy_sequence (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    ∃ p : ℕ → FiniteLaw (ℤ×ℤ),
      (∀ᶠ N in atTop, ∀ k : ℤ×ℤ, (p N).mass k =
        f ((k.1 : ℝ)/(N : ℝ),(k.2 : ℝ)/(N : ℝ))/
          ∑' j : ℤ×ℤ, f ((j.1 : ℝ)/(N : ℝ),(j.2 : ℝ)/(N : ℝ))) ∧
      Tendsto (fun N => entropy (p N)-2*Real.log (N : ℝ)) atTop
        (𝓝 (measureEntropy ((volume.prod volume).withDensity
          (fun z => ENNReal.ofReal (f z))) (volume.prod volume))) := by
  refine ⟨integerMeshLaw f hf hc hp,?_,lattice_joint_measure_entropy f hf hc hp hmass⟩
  have he : ∀ᶠ N in atTop, meshMass f (N-1) ≠ 0 :=
    (((meshMass_tendsto f hf hc hmass).comp (tendsto_sub_atTop_nat 1)).eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ hn => hn.ne')
  filter_upwards [he,eventually_ge_atTop 1] with N hZ hN
  intro k
  have hcast : ((N-1 : ℕ) : ℝ)+1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  dsimp only [integerMeshLaw]
  rw [latticeLawTotal,dif_pos hZ,latticeLaw_mass_normalized_samples]
  simp only [latticeValues,hcast]

end SumDifference.LatticeMesh
