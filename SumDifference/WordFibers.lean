/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.TypeClassCounts
noncomputable section
open scoped BigOperators Classical
open Equiv MulAction Nat
namespace SumDifference.Homogenization

def orbitFiberFinsetEquiv {α β : Type*} (n : ℕ) (w : Fin n → α) (h : α → β)
    (y : Fin n → β) :
    ((wordOrbit n w).filter (fun v => h ∘ v = y)) ≃
      {v : MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ w // h ∘ (v : Fin n → α) = y} where
  toFun v := ⟨⟨v.val,by simpa only [wordOrbit,Set.Finite.mem_toFinset] using
    (Finset.mem_filter.mp v.property).1⟩,(Finset.mem_filter.mp v.property).2⟩
  invFun v := ⟨v.val.val,Finset.mem_filter.mpr ⟨by
    simpa only [wordOrbit,Set.Finite.mem_toFinset] using v.val.property,v.property⟩⟩
  left_inv v := rfl
  right_inv v := rfl

theorem wordOrbit_filter_card_uniform {α β : Type*} (n : ℕ) (w : Fin n → α)
    (h : α → β) (y : Fin n → β) (hy : y ∈ wordOrbit n (h ∘ w)) :
    ((wordOrbit n w).filter (fun v => h ∘ v = y)).card =
      ((wordOrbit n w).filter (fun v => h ∘ v = h ∘ w)).card := by
  have hy' : y ∈ MulAction.orbit (Equiv.Perm (Fin n))ᵈᵐᵃ (h ∘ w) := by
    simpa only [wordOrbit,Set.Finite.mem_toFinset] using hy
  calc
    _ = Nat.card ((wordOrbit n w).filter (fun v => h ∘ v = y)) := (Nat.card_eq_finsetCard _).symm
    _ = _ := Nat.card_congr (orbitFiberFinsetEquiv n w h y)
    _ = _ := wordFiber_card_uniform n w h y hy'
    _ = _ := (Nat.card_congr (orbitFiberFinsetEquiv n w h (h ∘ w))).symm
    _ = _ := Nat.card_eq_finsetCard _


theorem wordOrbit_self_mem {α : Type*} (n : ℕ) (w : Fin n → α) :
    w ∈ wordOrbit n w := by
  simp only [wordOrbit,Set.Finite.mem_toFinset]
  exact MulAction.mem_orbit_self _

/-- Uniform fibers give an exact cardinality product, including zero length. -/
theorem wordOrbit_card_fiber_product {α β : Type*} (n : ℕ) (w : Fin n → α) (h : α → β) :
    (wordOrbit n w).card = (wordOrbit n (h ∘ w)).card *
      ((wordOrbit n w).filter (fun v => h ∘ v = h ∘ w)).card := by
  have hh := Finset.card_eq_sum_card_image (fun v : Fin n → α => h ∘ v) (wordOrbit n w)
  have hi := wordOrbit_image n w h
  rw [hi] at hh
  rw [hh]
  calc
    _ = ∑ _ ∈ wordOrbit n (h ∘ w),
        ((wordOrbit n w).filter (fun v => h ∘ v = h ∘ w)).card :=
      Finset.sum_congr rfl (fun y hy => wordOrbit_filter_card_uniform n w h y hy)
    _ = _ := by simp

theorem wordOrbit_fiber_nonempty {α β : Type*} (n : ℕ) (w : Fin n → α) (h : α → β) :
    ((wordOrbit n w).filter (fun v => h ∘ v = h ∘ w)).Nonempty :=
  ⟨w,Finset.mem_filter.mpr ⟨wordOrbit_self_mem n w,rfl⟩⟩

end SumDifference.Homogenization
