/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! Exact finite permutation orbits for the finite-set approximation in
homogenization: multinomial cardinalities, projection images and uniform
fibers. -/

noncomputable section
open scoped BigOperators Classical
open Equiv MulAction Nat
namespace SumDifference.Homogenization

theorem wordOrbit_finite {α : Type*} (n : ℕ) (w : Fin n → α) :
    (MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w).Finite := by
  letI : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv _ DomMulAct.mk
  exact Set.finite_range (fun g : (Equiv.Perm (Fin n))ᵈᵐᵃ => g • w)

/-- Coordinate permutations of a word, represented by a finite orbit. -/
def wordOrbit {α : Type*} (n : ℕ) (w : Fin n → α) : Finset (Fin n → α) :=
  (wordOrbit_finite n w).toFinset

theorem wordOrbit_card {α : Type*} [Fintype α] (n : ℕ) (w : Fin n → α) :
    (wordOrbit n w).card * ∏ a : α, (Fintype.card {i : Fin n // w i = a})! = n ! := by
  letI : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv _ DomMulAct.mk
  letI : Fintype (MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w) := Fintype.ofFinite _
  letI : Fintype (MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ w) := Fintype.ofFinite _
  have hh := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (Fin n))ᵈᵐᵃ w
  have hs : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ w) =
      ∏ a : α, (Fintype.card {i : Fin n // w i = a})! := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr MulOpposite.opEquiv,
      Nat.card_congr (DomMulAct.stabilizerMulEquiv w).toEquiv,Nat.card_pi]
    exact Finset.prod_congr rfl (fun a _ => by rw [Nat.card_eq_fintype_card,Fintype.card_perm])
  rw [hs] at hh
  have ho : Fintype.card (MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w) = (wordOrbit n w).card := by
    simp [wordOrbit]
  rw [ho] at hh
  have hgroup := Fintype.card_congr (DomMulAct.mk : Equiv.Perm (Fin n) ≃ (Equiv.Perm (Fin n))ᵈᵐᵃ)
  rw [← hgroup,Fintype.card_perm,Fintype.card_fin] at hh
  exact hh

/-- Applying a symbol map commutes exactly with the coordinate-permutation orbit. -/
theorem wordOrbit_image {α β : Type*} (n : ℕ)
    (w : Fin n → α) (h : α → β) :
    (wordOrbit n w).image (fun v => h ∘ v) = wordOrbit n (h ∘ w) := by
  ext v
  simp only [Finset.mem_image,wordOrbit,Set.Finite.mem_toFinset,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨x,⟨g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨g • w,⟨g,rfl⟩,rfl⟩

/-- Coordinate permutations give explicit bijections between projection fibers. -/
def wordFiberEquiv {α β : Type*} (n : ℕ) (w : Fin n → α) (h : α → β)
    (g : (Equiv.Perm (Fin n))ᵈᵐᵃ) :
    {v : MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w // h ∘ (v : Fin n → α) = h ∘ w} ≃
    {v : MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w // h ∘ (v : Fin n → α) = g • (h ∘ w)} where
  toFun v := ⟨g • v.val, by
    change g • (h ∘ (v.val : Fin n → α)) = g • (h ∘ w)
    rw [v.property]⟩
  invFun v := ⟨g⁻¹ • v.val, by
    change g⁻¹ • (h ∘ (v.val : Fin n → α)) = h ∘ w
    rw [v.property,inv_smul_smul]⟩
  left_inv v := Subtype.ext (inv_smul_smul g v.val)
  right_inv v := Subtype.ext (smul_inv_smul g v.val)

theorem wordFiber_card_uniform {α β : Type*}
    (n : ℕ) (w : Fin n → α) (h : α → β) (y : Fin n → β)
    (hy : y ∈ MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ (h ∘ w)) :
    Nat.card {v : MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w // h ∘ (v : Fin n → α) = y} =
      Nat.card {v : MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w // h ∘ (v : Fin n → α) = h ∘ w} := by
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hy
  exact Nat.card_congr (wordFiberEquiv n w h g).symm

/-- The orbit is exactly a multinomial type class in cardinality. -/
theorem wordOrbit_card_multinomial {α : Type*} [Fintype α] (n : ℕ) (w : Fin n → α) :
    (wordOrbit n w).card = Nat.multinomial Finset.univ
      (fun a => Fintype.card {i : Fin n // w i = a}) := by
  have hsum : ∑ a : α, Fintype.card {i : Fin n // w i = a} = n := by
    calc
      _ = Fintype.card (Σ a : α, {i : Fin n // w i = a}) := Fintype.card_sigma.symm
      _ = Fintype.card (Fin n) := Fintype.card_congr (Equiv.sigmaFiberEquiv w)
      _ = n := Fintype.card_fin n
  have hc := wordOrbit_card n w
  have hm := Nat.multinomial_spec Finset.univ (fun a => Fintype.card {i : Fin n // w i = a})
  rw [hsum] at hm
  have hp : 0 < ∏ a : α, (Fintype.card {i : Fin n // w i = a})! := by positivity
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    _ = n ! := by simpa only [mul_comm] using hc
    _ = _ := hm.symm

end SumDifference.Homogenization
