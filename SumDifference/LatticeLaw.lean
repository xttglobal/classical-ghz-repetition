/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.LatticeMesh
import Foundations.Entropy.FiniteEntropy
/-! Finite integer sample laws with arbitrary real probabilities.
The mesh area and integral normalizer are proved in `LatticeMesh`; this
constructor uses their exact identities. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators Classical
namespace SumDifference.LatticeMesh
open Foundations.Entropy

def latticeValues (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ×ℤ) :=
  f ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1))

def latticeSupport (f : ℝ×ℝ → ℝ) (hc : HasCompactSupport f) (n : ℕ) : Finset (ℤ×ℤ) :=
  (latticeSample_finite_support f hc n).toFinset

theorem latticeSupport_mem (f : ℝ×ℝ → ℝ) (hc : HasCompactSupport f) (n : ℕ) (k : ℤ×ℤ) :
    k ∈ latticeSupport f hc n ↔ latticeValues f n k ≠ 0 := by
  simp only [latticeSupport,Set.Finite.mem_toFinset,Function.mem_support,latticeValues]

def latticeAtom (f : ℝ×ℝ → ℝ) (n : ℕ) (k : ℤ×ℤ) :=
  (((n : ℝ)+1)⁻¹)^2*latticeValues f n k/meshMass f n

theorem latticeAtom_nonneg (f : ℝ×ℝ → ℝ) (hp : ∀ z, 0 ≤ f z) (n : ℕ) (k : ℤ×ℤ) :
    0 ≤ latticeAtom f n k :=
  div_nonneg (mul_nonneg (sq_nonneg _) (hp _)) (integral_nonneg (fun _ => hp _))

theorem latticeAtom_zero_off (f : ℝ×ℝ → ℝ) (hc : HasCompactSupport f) (n : ℕ)
    (k : ℤ×ℤ) (hk : k ∉ latticeSupport f hc n) : latticeAtom f n k = 0 := by
  have hz : latticeValues f n k = 0 := not_ne_iff.mp ((latticeSupport_mem f hc n k).not.mp hk)
  simp only [latticeAtom,hz,mul_zero,zero_div]

theorem latticeValues_tsum_eq (f : ℝ×ℝ → ℝ) (hc : HasCompactSupport f) (n : ℕ) :
    ∑' k, latticeValues f n k = ∑ k ∈ latticeSupport f hc n, latticeValues f n k := by
  apply tsum_eq_sum
  intro k hk
  exact not_ne_iff.mp ((latticeSupport_mem f hc n k).not.mp hk)

theorem latticeAtom_sum_one (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    ∑ k ∈ latticeSupport f hc n, latticeAtom f n k = 1 := by
  simp only [latticeAtom]
  rw [← Finset.sum_div,← Finset.mul_sum]
  rw [← latticeValues_tsum_eq f hc n]
  change ((((n : ℝ)+1)⁻¹)^2 * ∑' k : ℤ×ℤ,
    f ((k.1 : ℝ)/((n : ℝ)+1),(k.2 : ℝ)/((n : ℝ)+1))) / meshMass f n = 1
  rw [← meshMass_eq_lattice_sum f hf hc n,div_self hZ]

/-- The finite integer probability law with the normalized sample weights. -/
def latticeLaw (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) : FiniteLaw (ℤ×ℤ) :=
  FiniteLaw.ofWeights (latticeSupport f hc n) (latticeAtom f n)
    (latticeAtom_nonneg f hp n) (latticeAtom_sum_one f hf hc n hZ)
    (latticeAtom_zero_off f hc n)

@[simp] theorem latticeLaw_mass (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) (k : ℤ×ℤ) :
    (latticeLaw f hf hc hp n hZ).mass k = latticeAtom f n k := by
  simp only [latticeLaw,FiniteLaw.mass_ofWeights]


@[simp] theorem latticeLaw_support (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (n : ℕ) (hZ : meshMass f n ≠ 0) :
    (latticeLaw f hf hc hp n hZ).support = latticeSupport f hc n := by
  have ha : (((n : ℝ)+1)⁻¹)^2 ≠ 0 := by positivity
  ext k
  apply not_iff_not.mp
  rw [← FiniteLaw.mass_eq_zero,latticeLaw_mass,latticeSupport_mem]
  simp only [latticeAtom,div_eq_zero_iff,mul_eq_zero,ha,hZ,false_or,or_false,not_ne_iff]

end SumDifference.LatticeMesh
