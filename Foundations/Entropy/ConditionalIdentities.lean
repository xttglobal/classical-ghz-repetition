/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.FiniteInequalities

/-! Conditional pushforwards, chain identities and submodularity, with one
joint law throughout. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
open FiniteLaw
variable {α β γ δ : Type*}

namespace FiniteLaw

def mapFirst (f : α → δ) (p : FiniteLaw (α × β)) := map (fun z => (f z.1,z.2)) p

@[simp] theorem snd_mapFirst (f : α → δ) (p : FiniteLaw (α × β)) :
    snd (mapFirst f p) = snd p := by simp [snd, mapFirst, Function.comp_def]

theorem mass_mapFirst (f : α → δ) (p : FiniteLaw (α × β)) (x : δ) (y : β) :
    (mapFirst f p).mass (x,y) = ∑ a ∈ (fst p).support, if f a = x then p.mass (a,y) else 0 := by
  rw [mapFirst, mass_map]
  have he : (∑ z ∈ p.support, if (f z.1,z.2) = (x,y) then p.mass z else 0) =
      ∑ z ∈ (fst p).support ×ˢ (snd p).support,
        if (f z.1,z.2) = (x,y) then p.mass z else 0 := by
    apply sum_subset p.support_subset_product_marginals
    intro z _ hz
    simp [(mass_eq_zero _ _).mpr hz]
  simp only [Prod.mk.injEq] at he ⊢
  rw [he, sum_product]
  apply sum_congr rfl
  intro a ha
  by_cases hax : f a = x
  · simp only [Prod.mk.injEq, hax, true_and]
    rw [sum_eq_single y]
    · simp
    · intro b hb hby; simp [hby]
    · intro hy
      have hz : (a,y) ∉ p.support := fun hz => hy (mem_product.mp (p.support_subset_product_marginals hz)).2
      simp [(mass_eq_zero _ _).mpr hz]
  · simp [Prod.mk.injEq, hax]

end FiniteLaw

/-- Conditioning a pushed first coordinate equals pushing its conditional law. -/
theorem conditional_mapFirst (f : α → δ) (p : FiniteLaw (α × β)) (y : β)
    (hy : y ∈ (snd p).support) :
    conditional (mapFirst f p) y (by simpa using hy) = map f (conditional p y hy) := by
  apply ext_mass
  intro x
  rw [mass_conditional, snd_mapFirst, mass_mapFirst, mass_map]
  have hs : (conditional p y hy).support ⊆ (fst p).support := by
    intro a ha
    simp only [conditional, support_map, mem_image] at ha
    obtain ⟨z,hz,rfl⟩ := ha
    simpa only [fst, support_map] using mem_image_of_mem Prod.fst (support_fibreLaw_subset p y hy hz)
  have he : (∑ a ∈ (conditional p y hy).support, if f a = x then (conditional p y hy).mass a else 0) =
      ∑ a ∈ (fst p).support, if f a = x then (conditional p y hy).mass a else 0 := by
    apply sum_subset hs
    intro a _ ha
    simp [(mass_eq_zero _ _).mpr ha]
  rw [he, sum_div]
  apply sum_congr rfl
  intro a ha
  rw [mass_conditional]
  split_ifs <;> simp

theorem condEntropy_mapFirst (f : α → δ) (p : FiniteLaw (α × β)) :
    condEntropy (mapFirst f p) = ∑ y ∈ (snd p).support.attach,
      (snd p).mass y * entropy (map f (conditional p y y.property)) := by
  unfold condEntropy
  apply sum_bij (fun y _ => (⟨y.val, by simpa using y.property⟩ : {y // y ∈ (snd p).support}))
  · intro y hy; simp
  · intro a ha b hb he
    exact Subtype.ext (congrArg (fun z : {y // y ∈ (snd p).support} => z.val) he)
  · intro y hy
    refine ⟨⟨y.val, by simpa using y.property⟩, by simp, ?_⟩
    rfl
  · intro y hy
    apply congrArg₂ (fun a b : ℝ => a * b)
    · exact congrArg (fun q : FiniteLaw β => q.mass y.val) (snd_mapFirst f p)
    · exact congrArg entropy (conditional_mapFirst f p y (by simpa using y.property))

/-- H(X,Y|Z)=H(Y|Z)+H(X|Y,Z), using the weighted conditionals defined above. -/
theorem conditional_chain_rule (p : FiniteLaw ((α × β) × γ)) :
    condEntropy p = condEntropy (mapFirst Prod.snd p) +
      condEntropy (map (fun z => (z.1.1,(z.1.2,z.2))) p) := by
  have h1 := chain_rule p
  have h2 := chain_rule (mapFirst Prod.snd p)
  have h3 := chain_rule (map (fun z => (z.1.1,(z.1.2,z.2))) p)
  have hinj : Function.Injective (fun z : (α × β) × γ => (z.1.1,(z.1.2,z.2))) := by
    intro a b he
    rcases a with ⟨⟨a1,a2⟩,a3⟩
    rcases b with ⟨⟨b1,b2⟩,b3⟩
    simp only [Prod.mk.injEq] at he ⊢
    tauto
  rw [entropy_map_of_injective _ _ hinj] at h3
  have hs : snd (map (fun z => (z.1.1,(z.1.2,z.2))) p) = mapFirst Prod.snd p := by
    simp [snd, mapFirst, Function.comp_def]
  rw [hs] at h3
  rw [snd_mapFirst] at h2
  linarith

/-- Subadditivity holds inside each positive Z fibre and after averaging. -/
theorem conditional_subadditive (p : FiniteLaw ((α × β) × γ)) :
    condEntropy p ≤ condEntropy (mapFirst Prod.fst p) + condEntropy (mapFirst Prod.snd p) := by
  rw [condEntropy_mapFirst, condEntropy_mapFirst, ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have h := joint_subadditive (conditional p z z.property)
  have hm := mul_le_mul_of_nonneg_left h ((snd p).mass_nonneg z)
  simpa only [mul_add, fst, snd] using hm

/-- H(X,Y,Z)+H(Z)≤H(X,Z)+H(Y,Z) for the same arbitrary joint law. -/
theorem submodularity (p : FiniteLaw ((α × β) × γ)) :
    entropy p + entropy (snd p) ≤
      entropy (mapFirst Prod.fst p) + entropy (mapFirst Prod.snd p) := by
  have h := conditional_subadditive p
  have h1 := chain_rule p
  have h2 := chain_rule (mapFirst Prod.fst p)
  have h3 := chain_rule (mapFirst Prod.snd p)
  rw [snd_mapFirst] at h2 h3
  linarith

/-- Additional conditioning cannot increase the averaged conditional entropy. -/
theorem condEntropy_conditioning_le (p : FiniteLaw ((α × β) × γ)) :
    condEntropy (map (fun z => (z.1.1,(z.1.2,z.2))) p) ≤ condEntropy (mapFirst Prod.fst p) := by
  have h := conditional_subadditive p
  have hc := conditional_chain_rule p
  linarith

end Foundations.Entropy
