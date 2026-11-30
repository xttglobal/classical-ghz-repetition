/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointCyclicLift
import SumDifference.Ruzsa
import Foundations.Entropy.ConditionalIdentities

/-! Exact finite-law entropy identities for lifting a residue pair by independent
integer noise. The quotient and remainder determine each lifted scalar. -/

noncomputable section
open scoped BigOperators Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
open SumDifference.LatticeMesh SumDifference.EndpointCyclicLift
namespace SumDifference.EndpointResidueEncoding

def residueRow {m : ℕ} (a b : ℤ) (z : ZMod m × ZMod m) : ZMod m :=
  (a : ZMod m)*z.1 + (b : ZMod m)*z.2

def encode (m : ℕ) (x : ℤ × ZMod m) : ℤ := m*x.1+x.2.val

theorem encode_injective (m : ℕ) [NeZero m] : Function.Injective (encode m) := by
  rintro ⟨x,r⟩ ⟨y,s⟩ h
  have red (u : ℤ) (t : ZMod m) : ((encode m (u,t) : ℤ) : ZMod m) = t := by
    simp [encode]
  have hr : r = s := (red x r).symm.trans
    ((congrArg (fun t : ℤ => (t : ZMod m)) h).trans (red y s))
  subst s
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  exact Prod.ext (mul_left_cancel₀ hm (add_right_cancel h)) rfl

def encodePair (m : ℕ) (z : (ℤ×ℤ) × (ZMod m × ZMod m)) : ℤ×ℤ :=
  (encode m (z.1.1,z.2.1),encode m (z.1.2,z.2.2))

def liftLaw (m : ℕ) [NeZero m] (U : FiniteLaw (ℤ×ℤ)) (R : FiniteLaw (ZMod m × ZMod m)) :
    FiniteLaw (ℤ×ℤ) :=
  map (encodePair m) (prod U R)

theorem lift_entropy (m : ℕ) [NeZero m] (U : FiniteLaw (ℤ×ℤ)) (R : FiniteLaw (ZMod m × ZMod m)) :
    entropy (liftLaw m U R) = entropy U + entropy R := by
  rw [liftLaw,entropy_map_of_injective,entropy_prod]
  intro x y h
  have h₁ := encode_injective m (congrArg Prod.fst h)
  have h₂ := encode_injective m (congrArg Prod.snd h)
  exact Prod.ext (Prod.ext (congrArg (fun z : ℤ × ZMod m => z.1) h₁)
    (congrArg (fun z : ℤ × ZMod m => z.1) h₂))
    (Prod.ext (congrArg (fun z : ℤ × ZMod m => z.2) h₁)
      (congrArg (fun z : ℤ × ZMod m => z.2) h₂))

def carryPair (m : ℕ) (a b : ℤ) (z : ZMod m × ZMod m) : ℤ × ZMod m :=
  (latticeIntegerRow a b (z.1.val,z.2.val) / m,residueRow a b z)

theorem row_encode (m : ℕ) [NeZero m] (a b : ℤ)
    (z : (ℤ×ℤ) × (ZMod m × ZMod m)) :
    latticeIntegerRow a b (encodePair m z) =
      encode m (latticeIntegerRow a b z.1 + (carryPair m a b z.2).1, residueRow a b z.2) := by
  let t := latticeIntegerRow a b (z.2.1.val,z.2.2.val)
  have hr : (t : ZMod m) = residueRow a b z.2 := by simp [t,latticeIntegerRow,residueRow]
  have hd : ↑(residueRow a b z.2).val + (m:ℤ)*(t / m) = t := by
    rw [← hr, ZMod.val_intCast, Int.emod_add_mul_ediv]
  change a*((m:ℤ)*z.1.1+z.2.1.val)+b*((m:ℤ)*z.1.2+z.2.2.val) =
    m*(a*z.1.1+b*z.1.2+t/m)+(residueRow a b z.2).val
  dsimp [t,latticeIntegerRow] at hd ⊢
  linear_combination -hd

private def associate {α β γ : Type*} (p : FiniteLaw α) (q : FiniteLaw (β×γ)) :=
  map (Equiv.prodAssoc α β γ).symm (prod p q)

private theorem snd_associate {α β γ : Type*} (p : FiniteLaw α) (q : FiniteLaw (β×γ)) :
    snd (associate p q) = snd q := by
  rw [associate,snd,map_comp]
  exact Ruzsa.map_snd_prod p q Prod.snd

private theorem conditional_associate {α β γ : Type*} (p : FiniteLaw α) (q : FiniteLaw (β×γ))
    (j : γ) (hj : j ∈ (snd (associate p q)).support) :
    conditional (associate p q) j hj = prod p (conditional q j (by simpa [snd_associate] using hj)) := by
  apply ext_mass
  rintro ⟨u,c⟩
  rw [mass_conditional, mass_prod, mass_conditional, snd_associate, associate, finiteLaw_equiv_mass]
  simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, mass_prod, mul_div_assoc]

private theorem sum_prod_carry (p r : FiniteLaw ℤ) :
    map (fun z : ℤ×ℤ => z.1+z.2) (prod p r) = addCarry r p := by
  apply ext_mass
  intro k
  rw [mass_map, support_prod, Finset.sum_product, Finset.sum_comm, addCarry_mass]
  apply Finset.sum_congr rfl
  intro c _
  simp only [mass_prod]
  rw [Finset.sum_eq_single (k-c)]
  · simp [mul_comm]
  · intro u _ hu
    simp [show u+c ≠ k from fun h => hu (eq_sub_of_add_eq h)]
  · intro hu
    simp [(p.mass_eq_zero _).mpr hu]

private def sumTagged {γ : Type*} (p : FiniteLaw ℤ) (q : FiniteLaw (ℤ×γ)) :=
  mapFirst (fun z : ℤ×ℤ => z.1+z.2) (associate p q)

private theorem snd_sumTagged {γ : Type*} (p : FiniteLaw ℤ) (q : FiniteLaw (ℤ×γ)) :
    snd (sumTagged p q) = snd q := by simp [sumTagged,snd_associate]

private theorem conditional_sumTagged {γ : Type*} (p : FiniteLaw ℤ) (q : FiniteLaw (ℤ×γ))
    (j : γ) (hj : j ∈ (snd (sumTagged p q)).support) :
    conditional (sumTagged p q) j hj =
      addCarry (conditional q j (by simpa [snd_sumTagged] using hj)) p := by
  have hs : j ∈ (snd (associate p q)).support := by simpa [sumTagged] using hj
  exact (conditional_mapFirst _ _ _ hs).trans (by rw [conditional_associate, sum_prod_carry])

/-- Given an arbitrary side tag, adding independent integer noise has conditional
entropy equal to a residue-weighted average of the corresponding carry mixtures. -/
theorem independent_tagged_entropy {α γ δ : Type*} (p : FiniteLaw ℤ) (r : FiniteLaw α)
    (data : α → ℤ × γ) (code : ℤ × γ → δ) (hinj : Function.Injective code) :
    let q := map data r
    entropy (map (fun z : ℤ × α => code (z.1+(data z.2).1,(data z.2).2)) (prod p r)) =
      entropy (snd q) + ∑ j ∈ (snd q).support.attach, (snd q).mass j *
        entropy (addCarry (conditional q j j.property) p) := by
  let q := map data r
  let tag := sumTagged p q
  have he : map (fun z : ℤ × α => code (z.1+(data z.2).1,(data z.2).2)) (prod p r) =
      map code tag := by
    unfold tag sumTagged associate mapFirst q
    rw [show prod p (map data r) = map (Prod.map id data) (prod p r) by rw [Ruzsa.map_prod]; simp]
    simp only [map_comp]
    rfl
  dsimp only
  rw [he,entropy_map_of_injective _ _ hinj,chain_rule]
  have htag : snd tag = snd q := snd_sumTagged p q
  rw [htag]
  congr 1
  let c (j : γ) := if h : j ∈ (snd q).support then conditional q j h else dirac 0
  have hc (j : γ) (h : j ∈ (snd tag).support) : conditional tag j h = addCarry (c j) p := by
    have hj : j ∈ (snd q).support := by rw [← htag]; exact h
    rw [conditional_sumTagged,show c j = conditional q j hj from dif_pos hj]
  unfold condEntropy
  simp only [hc]
  rw [Finset.sum_attach (snd tag).support (fun j => (snd tag).mass j * entropy (addCarry (c j) p)),htag]
  rw [← Finset.sum_attach (snd q).support (fun j => (snd q).mass j * entropy (addCarry (c j) p))]
  apply Finset.sum_congr rfl
  intro j _
  rw [show c j = conditional q j j.property from dif_pos j.property]

private theorem snd_carryPair (m : ℕ) (R : FiniteLaw (ZMod m × ZMod m)) (a b : ℤ) :
    snd (map (carryPair m a b) R) = map (residueRow a b) R := by
  rw [snd,map_comp]
  rfl

/-- A conditional carry for a positive residue fibre. -/
def conditionalCarry (m : ℕ) (R : FiniteLaw (ZMod m × ZMod m)) (a b : ℤ)
    (j : (map (residueRow a b) R).support) : FiniteLaw ℤ :=
  conditional (map (carryPair m a b) R) j (by rw [snd_carryPair]; exact j.property)

theorem lift_row_entropy (m : ℕ) [NeZero m] (U : FiniteLaw (ℤ×ℤ))
    (R : FiniteLaw (ZMod m × ZMod m)) (a b : ℤ) :
    entropy (map (latticeIntegerRow a b) (liftLaw m U R)) =
      entropy (map (residueRow a b) R) +
        ∑ j ∈ (map (residueRow a b) R).support.attach, (map (residueRow a b) R).mass j *
          entropy (addCarry (conditionalCarry m R a b j) (map (latticeIntegerRow a b) U)) := by
  let p := map (latticeIntegerRow a b) U
  let q := map (carryPair m a b) R
  let tagged := sumTagged p q
  have he : map (latticeIntegerRow a b) (liftLaw m U R) = map (encode m) tagged := by
    unfold tagged sumTagged associate mapFirst p q liftLaw
    rw [← Ruzsa.map_prod]
    simp only [map_comp]
    congr 1
    exact funext (row_encode m a b)
  rw [he, entropy_map_of_injective _ _ (encode_injective m), chain_rule]
  let r := map (residueRow a b) R
  have hr : snd tagged = r := (snd_sumTagged p q).trans (snd_carryPair m R a b)
  rw [hr]
  congr 1
  let c (j : ZMod m) : FiniteLaw ℤ :=
    if h : j ∈ r.support then conditionalCarry m R a b ⟨j,h⟩ else dirac 0
  have hc (j : ZMod m) (h : j ∈ (snd tagged).support) :
      conditional tagged j h = addCarry (c j) p := by
    rw [conditional_sumTagged]
    have hj : j ∈ r.support := by rw [← hr]; exact h
    rw [show c j = conditionalCarry m R a b ⟨j,hj⟩ from dif_pos hj]
    rfl
  unfold condEntropy
  simp only [hc]
  rw [Finset.sum_attach (snd tagged).support (fun j =>
    (snd tagged).mass j * entropy (addCarry (c j) p)), hr]
  rw [← Finset.sum_attach r.support (fun j => r.mass j * entropy (addCarry (c j) p))]
  apply Finset.sum_congr rfl
  intro j _
  rw [show c j = conditionalCarry m R a b j from dif_pos j.property]

end SumDifference.EndpointResidueEncoding

