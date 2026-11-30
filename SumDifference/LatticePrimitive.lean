/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.LatticeProjection
import SumDifference.LatticeArithmetic
import SumDifference.LatticeTransport
import SumDifference.GaussianProjections

/-! The full primitive lattice entropy lemma. Integer determinant-one
coordinates permute the finite sample laws; analytic marginal limits
therefore give every primitive row for one fixed integer pair sequence. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators Classical
namespace SumDifference.LatticeMesh
open Foundations.Entropy SumDifference.GaussianEntropy SumDifference.LatticeTransport

/-- Integer determinant-one coordinates, with their explicit inverse. -/
def integerCoordinateEquiv (a b c d : ℤ) (h : a*d-b*c = 1) : (ℤ×ℤ) ≃ (ℤ×ℤ) where
  toFun z := (a*z.1+b*z.2,c*z.1+d*z.2)
  invFun z := (d*z.1-b*z.2,-c*z.1+a*z.2)
  left_inv z := Prod.ext (SumDifference.LatticeArithmetic.integer_inverse a b c d h z.1 z.2).1
    (SumDifference.LatticeArithmetic.integer_inverse a b c d h z.1 z.2).2
  right_inv z := by
    apply Prod.ext
    · change a*(d*z.1-b*z.2)+b*(-c*z.1+a*z.2) = z.1
      calc
        _ = (a*d-b*c)*z.1 := by ring
        _ = _ := by rw [h,one_mul]
    · change c*(d*z.1-b*z.2)+d*(-c*z.1+a*z.2) = z.2
      calc
        _ = (a*d-b*c)*z.2 := by ring
        _ = _ := by rw [h,one_mul]

@[simp] theorem integerCoordinateEquiv_apply (a b c d : ℤ) (h) (z : ℤ×ℤ) :
    integerCoordinateEquiv a b c d h z = (a*z.1+b*z.2,c*z.1+d*z.2) := rfl
@[simp] theorem integerCoordinateEquiv_symm_apply (a b c d : ℤ) (h) (z : ℤ×ℤ) :
    (integerCoordinateEquiv a b c d h).symm z = (d*z.1-b*z.2,-c*z.1+a*z.2) := rfl

theorem integer_det_real (a b c d : ℤ) (h : a*d-b*c = 1) :
    (a : ℝ)*d-b*c = 1 := by exact_mod_cast h

def transportedDensity (f : ℝ×ℝ → ℝ) (a b c d : ℤ) (h : a*d-b*c = 1) : ℝ×ℝ → ℝ :=
  f ∘ (coordinateMeasurableEquiv a b c d (integer_det_real a b c d h)).symm

theorem transportedDensity_continuous (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (a b c d : ℤ) (h : a*d-b*c = 1) : Continuous (transportedDensity f a b c d h) :=
  hf.comp (coordinateEquiv (a : ℝ) b c d (integer_det_real a b c d h)).toContinuousLinearEquiv.symm.continuous

theorem transportedDensity_compact (f : ℝ×ℝ → ℝ) (hc : HasCompactSupport f)
    (a b c d : ℤ) (h : a*d-b*c = 1) : HasCompactSupport (transportedDensity f a b c d h) :=
  hc.comp_homeomorph (coordinateEquiv (a : ℝ) b c d
    (integer_det_real a b c d h)).toContinuousLinearEquiv.toHomeomorph.symm

theorem transportedDensity_nonneg (f : ℝ×ℝ → ℝ) (hp : ∀ z, 0 ≤ f z)
    (a b c d : ℤ) (h : a*d-b*c = 1) : ∀ z, 0 ≤ transportedDensity f a b c d h z :=
  fun _ => hp _

theorem transportedDensity_mass (f : ℝ×ℝ → ℝ) (a b c d : ℤ) (h : a*d-b*c = 1) :
    ∫ z, transportedDensity f a b c d h z ∂volume.prod volume =
      ∫ z, f z ∂volume.prod volume :=
  ((coordinateMeasurableEquiv_preserves_volume (a : ℝ) b c d
    (integer_det_real a b c d h)).symm _).integral_comp' f

theorem transportedDensity_law (f : ℝ×ℝ → ℝ) (a b c d : ℤ) (h : a*d-b*c = 1) :
    ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map
      (coordinateMeasurableEquiv a b c d (integer_det_real a b c d h)) =
    (volume.prod volume).withDensity (fun z => ENNReal.ofReal (transportedDensity f a b c d h z)) := by
  exact density_map_symm _ _ ((coordinateMeasurableEquiv_preserves_volume
    (a : ℝ) b c d (integer_det_real a b c d h)).symm _) _

/-- A unimodular change permutes all integer samples exactly. -/
theorem transportedDensity_samples (f : ℝ×ℝ → ℝ) (a b c d : ℤ) (h : a*d-b*c = 1)
    (n : ℕ) (k : ℤ×ℤ) :
    latticeValues (transportedDensity f a b c d h) n k =
      latticeValues f n ((integerCoordinateEquiv a b c d h).symm k) := by
  unfold latticeValues transportedDensity
  simp only [Function.comp_apply,coordinateMeasurableEquiv_symm_apply,
    integerCoordinateEquiv_symm_apply,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_neg]
  congr 1
  apply Prod.ext <;> dsimp only <;> ring

/-- Hence the finite sampled normalizer is unchanged, at every index. -/
theorem transportedDensity_meshMass (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (a b c d : ℤ) (h : a*d-b*c = 1) (n : ℕ) :
    meshMass (transportedDensity f a b c d h) n = meshMass f n := by
  rw [meshMass_eq_lattice_sum _ (transportedDensity_continuous f hf a b c d h)
    (transportedDensity_compact f hc a b c d h),meshMass_eq_lattice_sum f hf hc]
  change _*(∑' k, latticeValues (transportedDensity f a b c d h) n k) =
    _*(∑' k, latticeValues f n k)
  simp_rw [transportedDensity_samples]
  rw [(integerCoordinateEquiv a b c d h).symm.tsum_eq]

/-- Exact pushforward masses under an equivalence, including zero atoms. -/
theorem finiteLaw_equiv_mass {α β : Type*} (p : FiniteLaw α) (e : α ≃ β) (k : β) :
    (FiniteLaw.map e p).mass k = p.mass (e.symm k) := by
  by_cases hk : e.symm k ∈ p.support
  · simpa only [e.apply_symm_apply] using FiniteLaw.mass_map_of_injOn e p e.injective.injOn hk
  · have hk' : k ∉ (FiniteLaw.map e p).support := by
      rw [FiniteLaw.support_map]
      simpa only [Finset.mem_image,not_exists,not_and] using
        (show ∀ z ∈ p.support, e z ≠ k from fun z hz he => hk (by simpa [← he] using hz))
    rw [(FiniteLaw.mass_eq_zero _ _).mpr hk',(FiniteLaw.mass_eq_zero _ _).mpr hk]

/-- The integer sample law transports under the same integer equivalence. -/
theorem transportedDensity_latticeLaw (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (a b c d : ℤ) (h : a*d-b*c = 1) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    latticeLaw (transportedDensity f a b c d h)
      (transportedDensity_continuous f hf a b c d h)
      (transportedDensity_compact f hc a b c d h)
      (transportedDensity_nonneg f hp a b c d h) n
      (by rw [transportedDensity_meshMass f hf hc a b c d h]; exact hZ) =
    FiniteLaw.map (integerCoordinateEquiv a b c d h) (latticeLaw f hf hc hp n hZ) := by
  apply FiniteLaw.ext_mass
  intro k
  rw [finiteLaw_equiv_mass,latticeLaw_mass,latticeLaw_mass]
  unfold latticeAtom
  rw [transportedDensity_samples,transportedDensity_meshMass f hf hc a b c d h]

/-- Entropy of the primitive projection of a compact density is integrable. -/
theorem primitive_projection_entropy_integrable (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (a b : ℤ) (hprim : Int.gcd a b = 1) :
    entropyIntegrable (((volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (f z))).map
        (fun z => (a : ℝ)*z.1+(b : ℝ)*z.2)) volume := by
  obtain ⟨c,d,hd⟩ := SumDifference.LatticeArithmetic.primitive_completion a b hprim
  have hh := compactMarginal_projection_entropy_integrable
    (transportedDensity f a b c d hd) (transportedDensity_continuous f hf a b c d hd)
    (transportedDensity_compact f hc a b c d hd) (transportedDensity_nonneg f hp a b c d hd)
  rw [← transportedDensity_law,Measure.map_map measurable_fst
    (coordinateMeasurableEquiv a b c d (integer_det_real a b c d hd)).measurable] at hh
  convert hh using 1
  congr 1
  funext z
  simp only [Function.comp_apply,coordinateMeasurableEquiv_apply]

def latticeIntegerRow (a b : ℤ) (z : ℤ×ℤ) : ℤ := a*z.1+b*z.2
def latticeRealRow (a b : ℤ) (z : ℝ×ℝ) : ℝ := (a : ℝ)*z.1+(b : ℝ)*z.2

theorem transportedDensity_projection_law (f : ℝ×ℝ → ℝ) (a b c d : ℤ)
    (h : a*d-b*c = 1) :
    ((volume.prod volume).withDensity (fun z =>
      ENNReal.ofReal (transportedDensity f a b c d h z))).map Prod.fst =
    ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map (latticeRealRow a b) := by
  rw [← transportedDensity_law,Measure.map_map measurable_fst
    (coordinateMeasurableEquiv a b c d (integer_det_real a b c d h)).measurable]
  congr 1
  funext z
  simp only [Function.comp_apply,coordinateMeasurableEquiv_apply,latticeRealRow]

/-- Primitive-row Shannon limit for one fixed integer sample law sequence. -/
theorem lattice_primitive_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1)
    (a b : ℤ) (hprim : Int.gcd a b = 1) :
    Tendsto (fun n => entropy (FiniteLaw.map (latticeIntegerRow a b)
      (latticeLawTotal f hf hc hp n))-Real.log ((n : ℝ)+1)) atTop
      (𝓝 (measureEntropy (((volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (f z))).map (latticeRealRow a b)) volume)) := by
  obtain ⟨c,d,hd⟩ := SumDifference.LatticeArithmetic.primitive_completion a b hprim
  let g := transportedDensity f a b c d hd
  have hg : Continuous g := transportedDensity_continuous f hf a b c d hd
  have hgc : HasCompactSupport g := transportedDensity_compact f hc a b c d hd
  have hgp : ∀ z, 0 ≤ g z := transportedDensity_nonneg f hp a b c d hd
  have hgm : ∫ z, g z ∂volume.prod volume = 1 :=
    (transportedDensity_mass f a b c d hd).trans hmass
  have ht := lattice_fst_entropy_tendsto g hg hgc hgp hgm
  rw [transportedDensity_projection_law] at ht
  have he : ∀ᶠ n in atTop, meshMass f n ≠ 0 :=
    ((meshMass_tendsto f hf hc hmass).eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ hn => hn.ne')
  apply ht.congr'
  filter_upwards [he] with n hn
  have hgn : meshMass g n ≠ 0 := by
    rw [transportedDensity_meshMass f hf hc a b c d hd]
    exact hn
  have hl : FiniteLaw.fst (latticeLawTotal g hg hgc hgp n) =
      FiniteLaw.map (latticeIntegerRow a b) (latticeLawTotal f hf hc hp n) := by
    simp only [latticeLawTotal,dif_pos hgn,dif_pos hn]
    rw [transportedDensity_latticeLaw f hf hc hp a b c d hd n hn]
    rw [FiniteLaw.fst,FiniteLaw.map_comp]
    rfl
  rw [hl]

/-- The limit at mesh scale N, using precisely the law sequence in the joint limit. -/
theorem lattice_primitive_entropy_nat_scale (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1)
    (a b : ℤ) (hprim : Int.gcd a b = 1) :
    Tendsto (fun N => entropy (FiniteLaw.map (latticeIntegerRow a b)
      (integerMeshLaw f hf hc hp N))-Real.log (N : ℝ)) atTop
      (𝓝 (measureEntropy (((volume.prod volume).withDensity
        (fun z => ENNReal.ofReal (f z))).map (latticeRealRow a b)) volume)) := by
  have ht := (lattice_primitive_entropy_tendsto f hf hc hp hmass a b hprim).comp (tendsto_sub_atTop_nat 1)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hcast : ((N-1 : ℕ) : ℝ)+1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  simp only [Function.comp_def,integerMeshLaw,hcast]

/-- The complete lattice lemma (Lemma 1.7 of the companion paper *Lower bounds for sum–difference exponents*):
one finite integer pair sequence, with its exact eventual sample weights, joint
entropy limit and every primitive integer-row entropy limit. -/
theorem primitive_lattice_entropy_sequence (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    ∃ p : ℕ → FiniteLaw (ℤ×ℤ),
      (∀ᶠ N in atTop, ∀ k : ℤ×ℤ, (p N).mass k =
        f ((k.1 : ℝ)/(N : ℝ),(k.2 : ℝ)/(N : ℝ))/
          ∑' j : ℤ×ℤ, f ((j.1 : ℝ)/(N : ℝ),(j.2 : ℝ)/(N : ℝ))) ∧
      Tendsto (fun N => entropy (p N)-2*Real.log (N : ℝ)) atTop
        (𝓝 (measureEntropy ((volume.prod volume).withDensity
          (fun z => ENNReal.ofReal (f z))) (volume.prod volume))) ∧
      ∀ a b : ℤ, Int.gcd a b = 1 →
        Tendsto (fun N => entropy (FiniteLaw.map (latticeIntegerRow a b) (p N))-Real.log (N : ℝ)) atTop
          (𝓝 (measureEntropy (((volume.prod volume).withDensity
            (fun z => ENNReal.ofReal (f z))).map (latticeRealRow a b)) volume)) := by
  refine ⟨integerMeshLaw f hf hc hp,?_,lattice_joint_measure_entropy f hf hc hp hmass,
    fun a b hprim => lattice_primitive_entropy_nat_scale f hf hc hp hmass a b hprim⟩
  -- The joint construction identifies this exact sequence and its eventual weights.
  have he : ∀ᶠ n in atTop, meshMass f n ≠ 0 :=
    ((meshMass_tendsto f hf hc hmass).eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ hn => hn.ne')
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually he,eventually_ge_atTop 1] with N hn hN
  intro k
  have hcast : ((N-1 : ℕ) : ℝ)+1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  simp only [integerMeshLaw,latticeLawTotal,dif_pos hn,latticeLaw_mass_normalized_samples,latticeValues,hcast]

end SumDifference.LatticeMesh
