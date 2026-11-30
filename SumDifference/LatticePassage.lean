/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.LatticePrimitive
import SumDifference.GaussianPassage

/-! The analytic implication from the finite integer balanced entropy
inequality to continuous compact densities and Gaussian laws. The finite
inequality, which homogenization supplies, is a hypothesis. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators Classical
namespace SumDifference.LatticeMesh
open Foundations.Entropy SumDifference.GaussianEntropy

theorem finset_sup'_sub_const {α : Type*} (R : Finset α) (hR : R.Nonempty)
    (F : α → ℝ) (t : ℝ) :
    R.sup' hR (fun u => F u-t) = R.sup' hR F-t := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro u hu
    exact sub_le_sub_right (Finset.le_sup' F hu) t
  · apply sub_le_iff_le_add.mpr
    apply Finset.sup'_le
    intro u hu
    exact (sub_le_iff_le_add.mp (Finset.le_sup' (fun u => F u-t) hu))

/-- The balanced finite integer entropy statement. The theorems below take it
as a hypothesis; homogenization supplies it. -/
def integerBalancedValid (R : Finset (ℤ×ℤ)) (hR : R.Nonempty) (u : ℤ×ℤ) (β : ℝ) : Prop :=
  ∀ p : FiniteLaw (ℤ×ℤ),
    (2-β)*entropy (FiniteLaw.map (latticeIntegerRow u.1 u.2) p)+(β-1)*entropy p ≤
      β*R.sup' hR (fun v => entropy (FiniteLaw.map (latticeIntegerRow v.1 v.2) p))

/-- Exact cancellation of the logarithmic grid terms, followed by the lattice
limit. The only inequality hypothesis is the finite integer balanced
inequality. -/
theorem integer_entropy_inequality_extends_to_compact
    (R : Finset (ℤ×ℤ)) (hR : R.Nonempty) (hRows : ∀ v ∈ R, Int.gcd v.1 v.2 = 1)
    (u : ℤ×ℤ) (hu : Int.gcd u.1 u.2 = 1) (β : ℝ)
    (hfinite : integerBalancedValid R hR u β)
    (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    let μ := (volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))
    (2-β)*measureEntropy (μ.map (latticeRealRow u.1 u.2)) volume+
      (β-1)*measureEntropy μ (volume.prod volume) ≤
      β*R.sup' hR (fun v => measureEntropy (μ.map (latticeRealRow v.1 v.2)) volume) := by
  let p := integerMeshLaw f hf hc hp
  let μ := (volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))
  have hout := lattice_primitive_entropy_nat_scale f hf hc hp hmass u.1 u.2 hu
  have hjoint := lattice_joint_measure_entropy f hf hc hp hmass
  have hmax : Tendsto (fun N => R.sup' hR (fun v =>
      entropy (FiniteLaw.map (latticeIntegerRow v.1 v.2) (p N))-Real.log (N : ℝ))) atTop
      (𝓝 (R.sup' hR (fun v => measureEntropy (μ.map (latticeRealRow v.1 v.2)) volume))) :=
    Filter.Tendsto.finset_sup'_nhds_apply hR
      (fun v hv => lattice_primitive_entropy_nat_scale f hf hc hp hmass v.1 v.2 (hRows v hv))
  have hlim := ((hout.const_mul (2-β)).add (hjoint.const_mul (β-1))).sub (hmax.const_mul β)
  apply sub_nonpos.mp
  apply le_of_tendsto hlim
  refine Eventually.of_forall (fun N => ?_)
  rw [finset_sup'_sub_const]
  have hn := hfinite (p N)
  change (2-β)*(entropy (FiniteLaw.map (latticeIntegerRow u.1 u.2) (p N))-Real.log (N : ℝ))+
    (β-1)*(entropy (p N)-2*Real.log (N : ℝ))-
    β*(R.sup' hR (fun v => entropy (FiniteLaw.map (latticeIntegerRow v.1 v.2) (p N)))-
      Real.log (N : ℝ)) ≤ 0
  calc
    _ = (2-β)*entropy (FiniteLaw.map (latticeIntegerRow u.1 u.2) (p N))+
        (β-1)*entropy (p N)-
        β*R.sup' hR (fun v => entropy (FiniteLaw.map (latticeIntegerRow v.1 v.2) (p N))) := by ring
    _ ≤ 0 := sub_nonpos.mpr hn

def realRowOfInteger (u : ℤ×ℤ) : ℝ×ℝ := ((u.1 : ℝ),(u.2 : ℝ))

@[simp] theorem rowProjection_integer (u : ℤ×ℤ) :
    ⇑(rowProjection (realRowOfInteger u)) = latticeRealRow u.1 u.2 := rfl

theorem primitive_realRow_nonzero (u : ℤ×ℤ) (hu : Int.gcd u.1 u.2 = 1) :
    (realRowOfInteger u).1 ≠ 0 ∨ (realRowOfInteger u).2 ≠ 0 := by
  by_contra h
  push Not at h
  change (u.1 : ℝ) = 0 ∧ (u.2 : ℝ) = 0 at h
  have h1 : u.1 = 0 := by exact_mod_cast h.1
  have h2 : u.2 = 0 := by exact_mod_cast h.2
  simp [h1,h2] at hu

/-- The analytic chain from a finite integer balanced inequality to
Gaussian laws. The only inequality hypothesis is `hfinite`, which
homogenization supplies. -/
theorem integer_entropy_inequality_extends_to_gaussian
    (R : Finset (ℤ×ℤ)) (hR : R.Nonempty) (hRows : ∀ v ∈ R, Int.gcd v.1 v.2 = 1)
    (u : ℤ×ℤ) (hu : Int.gcd u.1 u.2 = 1) (β : ℝ)
    (hfinite : integerBalancedValid R hR u β) (G : NondegenerateGaussianPair) :
    balancedEntropy G.law (R.image realRowOfInteger) (hR.image realRowOfInteger)
      (realRowOfInteger u) β ≤ 0 := by
  apply compact_entropy_inequality_extends_to_gaussian
    (R.image realRowOfInteger) (hR.image realRowOfInteger) _
      (realRowOfInteger u) (primitive_realRow_nonzero u hu) β _ G
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact primitive_realRow_nonzero w (hRows w hw)
  · intro μ hμ
    obtain ⟨f,hf,hc,hp,hmass,rfl⟩ := hμ
    have hh := integer_entropy_inequality_extends_to_compact R hR hRows u hu β
      hfinite f hf.continuous hc hp hmass
    apply sub_nonpos.mpr
    change (2-β)*projectedEntropy _ (realRowOfInteger u)+
      (β-1)*measureEntropy _ (volume.prod volume) ≤
        β*maxProjectedEntropy _ (R.image realRowOfInteger) _
    simpa only [projectedEntropy,maxProjectedEntropy,Finset.sup'_image,
      Function.comp_apply,rowProjection_integer] using hh

end SumDifference.LatticeMesh
