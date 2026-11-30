/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.ConditionalIdentities
import Foundations.Entropy.RationalPair

noncomputable section
open scoped Classical BigOperators
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.Ruzsa

 theorem mass_map_equiv {α β : Type*} (p : FiniteLaw α) (e : α ≃ β) (y : β) :
    (FiniteLaw.map e p).mass y = p.mass (e.symm y) := by
  rw [FiniteLaw.mass_map,Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x hx hne
    have hxy : e x ≠ y := by intro h; exact hne (by rw [← h]; simp)
    simp [hxy]
  · intro hx
    simp [(FiniteLaw.mass_eq_zero p _).mpr hx]

 theorem prod_swap {α β : Type*} (p : FiniteLaw α) (q : FiniteLaw β) :
    FiniteLaw.map (Equiv.prodComm α β) (FiniteLaw.prod p q) = FiniteLaw.prod q p := by
  apply FiniteLaw.ext_mass
  intro z
  rw [mass_map_equiv]
  simp only [Equiv.prodComm_symm,Equiv.prodComm_apply,FiniteLaw.mass_prod,mul_comm]
  rfl

 theorem prod_assoc {α β γ : Type*} (p : FiniteLaw α) (q : FiniteLaw β) (r : FiniteLaw γ) :
    FiniteLaw.map (Equiv.prodAssoc α β γ) (FiniteLaw.prod (FiniteLaw.prod p q) r) =
      FiniteLaw.prod p (FiniteLaw.prod q r) := by
  apply FiniteLaw.ext_mass
  intro z
  rw [mass_map_equiv]
  simp only [Equiv.prodAssoc_symm_apply,FiniteLaw.mass_prod,mul_assoc]

 theorem map_prod {α β γ δ : Type*} (p : FiniteLaw α) (q : FiniteLaw β)
    (f : α → γ) (g : β → δ) :
    FiniteLaw.map (Prod.map f g) (FiniteLaw.prod p q) =
      FiniteLaw.prod (FiniteLaw.map f p) (FiniteLaw.map g q) := by
  apply FiniteLaw.ext_mass
  rintro ⟨u,v⟩
  simp only [FiniteLaw.mass_prod,FiniteLaw.mass_map,FiniteLaw.support_prod,Finset.sum_product,
    Prod.map_apply,Prod.mk.injEq]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hf : f x = u <;> by_cases hg : g y = v <;> simp [hf,hg]

 theorem map_fst_prod {α β γ : Type*} (p : FiniteLaw α) (q : FiniteLaw β) (f : α → γ) :
    FiniteLaw.map (fun z : α × β => f z.1) (FiniteLaw.prod p q) = FiniteLaw.map f p := by
  calc
    _ = FiniteLaw.map f (FiniteLaw.fst (FiniteLaw.prod p q)) := by rw [FiniteLaw.fst,FiniteLaw.map_comp]; rfl
    _ = _ := by rw [FiniteLaw.fst_prod]

 theorem map_snd_prod {α β γ : Type*} (p : FiniteLaw α) (q : FiniteLaw β) (f : β → γ) :
    FiniteLaw.map (fun z : α × β => f z.2) (FiniteLaw.prod p q) = FiniteLaw.map f q := by
  calc
    _ = FiniteLaw.map f (FiniteLaw.snd (FiniteLaw.prod p q)) := by rw [FiniteLaw.snd,FiniteLaw.map_comp]; rfl
    _ = _ := by rw [FiniteLaw.snd_prod]

 theorem entropy_independent_sum_ge_left (p q : FiniteLaw ℚ) :
    entropy p ≤ entropy (FiniteLaw.map (fun z : ℚ × ℚ => z.1+z.2) (FiniteLaw.prod p q)) := by
  let T := FiniteLaw.map (fun z : ℚ × ℚ => (z.1+z.2,z.2)) (FiniteLaw.prod p q)
  have hinj : Function.Injective (fun z : ℚ × ℚ => (z.1+z.2,z.2)) := by
    intro u v he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply Prod.ext
    · dsimp at h1 h2
      linarith
    · exact h2
  have hE : entropy T = entropy p+entropy q := by
    dsimp only [T]
    rw [entropy_map_of_injective _ _ hinj,entropy_prod]
  have hf : FiniteLaw.fst T = FiniteLaw.map (fun z : ℚ × ℚ => z.1+z.2) (FiniteLaw.prod p q) := by
    simp only [T,FiniteLaw.fst,FiniteLaw.map_comp,Function.comp_def]
  have hs : FiniteLaw.snd T = q := by
    simpa only [T,FiniteLaw.snd,FiniteLaw.map_comp,Function.comp_def] using FiniteLaw.snd_prod p q
  have h := joint_subadditive T
  rw [hE,hf,hs] at h
  linarith

/-- Ruzsa's triangle estimate with an independent intermediate law.
The two outer variables may have an arbitrary joint law. -/
 theorem improved_triangle (p : FiniteLaw (ℚ × ℚ)) (q : FiniteLaw ℚ) :
    entropy (FiniteLaw.map (fun z : ℚ × ℚ => z.1-z.2) p)+entropy q ≤
      entropy (FiniteLaw.map (fun z : (ℚ × ℚ) × ℚ => z.1.1-z.2) (FiniteLaw.prod p q))+
      entropy (FiniteLaw.map (fun z : (ℚ × ℚ) × ℚ => z.2-z.1.2) (FiniteLaw.prod p q)) := by
  let T := FiniteLaw.prod p q
  let u : (ℚ × ℚ) × ℚ → ℚ := fun z => z.1.1-z.2
  let v : (ℚ × ℚ) × ℚ → ℚ := fun z => z.2-z.1.2
  let w : (ℚ × ℚ) × ℚ → ℚ := fun z => z.1.1-z.1.2
  let F : (ℚ × ℚ) × ℚ → (ℚ × (ℚ × ℚ)) × ℚ := fun z => ((v z,z.1),w z)
  have hF : Function.Injective F := by
    intro x y he
    have hc := congrArg (fun z : (ℚ × (ℚ × ℚ)) × ℚ => z.1.2) he
    have hv := congrArg (fun z : (ℚ × (ℚ × ℚ)) × ℚ => z.1.1) he
    apply Prod.ext hc
    dsimp [F,v] at hc hv
    have hz := congrArg Prod.snd hc
    linarith
  have hSSA := submodularity (FiniteLaw.map F T)
  have hjoint : entropy (FiniteLaw.map F T) = entropy p+entropy q := by
    rw [entropy_map_of_injective _ _ hF,entropy_prod]
  have hw : FiniteLaw.snd (FiniteLaw.map F T) = FiniteLaw.map (fun z : ℚ × ℚ => z.1-z.2) p := by
    simp only [FiniteLaw.snd,FiniteLaw.map_comp,Function.comp_def,F,w]
    simpa only [T] using map_fst_prod p q (fun z : ℚ × ℚ => z.1-z.2)
  have hCW : entropy (FiniteLaw.mapFirst Prod.snd (FiniteLaw.map F T)) = entropy p := by
    have he : FiniteLaw.mapFirst Prod.snd (FiniteLaw.map F T) =
        FiniteLaw.map (fun z : ℚ × ℚ => (z,z.1-z.2)) p := by
      simp only [FiniteLaw.mapFirst,FiniteLaw.map_comp,Function.comp_def,F,w]
      simpa only [T] using map_fst_prod p q (fun z : ℚ × ℚ => (z,z.1-z.2))
    rw [he]
    exact entropy_map_of_injective _ _ (fun _ _ he => congrArg Prod.fst he)
  have hVW : entropy (FiniteLaw.mapFirst Prod.fst (FiniteLaw.map F T)) =
      entropy (FiniteLaw.map (fun z => (u z,v z)) T) := by
    have hi : Function.Injective (fun z : ℚ × ℚ => (z.2,z.1+z.2)) := by
      intro x y he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext
      · dsimp at h1 h2; linarith
      · exact h1
    have he : FiniteLaw.map (fun z : ℚ × ℚ => (z.2,z.1+z.2))
        (FiniteLaw.map (fun z => (u z,v z)) T) =
        FiniteLaw.mapFirst Prod.fst (FiniteLaw.map F T) := by
      simp only [FiniteLaw.mapFirst,FiniteLaw.map_comp]
      congr 1
      funext z
      dsimp [F,u,v,w]
      ext <;> ring
    rw [← he,entropy_map_of_injective _ _ hi]
  rw [hjoint,hw,hCW,hVW] at hSSA
  have hsub := joint_subadditive (FiniteLaw.map (fun z => (u z,v z)) T)
  simp only [FiniteLaw.fst,FiniteLaw.snd,FiniteLaw.map_comp,Function.comp_def] at hsub
  dsimp only [T,u,v] at hSSA hsub ⊢
  linarith

end SumDifference.Ruzsa

namespace SumDifference.Ruzsa

open scoped Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw

def differenceLaw (p q : FiniteLaw ℚ) := FiniteLaw.map (fun z : ℚ × ℚ => z.1-z.2) (FiniteLaw.prod p q)
def distance (p q : FiniteLaw ℚ) : ℝ := entropy (differenceLaw p q)-(entropy p+entropy q)/2

theorem entropy_independent_map_ge_left {α β γ : Type*} (p : FiniteLaw α) (q : FiniteLaw β)
    (f : α × β → γ) (hf : ∀ y, Function.Injective (fun x => f (x,y))) :
    entropy p ≤ entropy (FiniteLaw.map f (FiniteLaw.prod p q)) := by
  let T := FiniteLaw.map (fun z : α × β => (f z,z.2)) (FiniteLaw.prod p q)
  have hinj : Function.Injective (fun z : α × β => (f z,z.2)) := by
    intro ⟨x,y⟩ ⟨x',y'⟩ he
    have hy : y = y' := congrArg Prod.snd he
    subst y'
    exact Prod.ext (hf y (congrArg Prod.fst he)) rfl
  have hE : entropy T = entropy p+entropy q := by
    dsimp only [T]
    rw [entropy_map_of_injective _ _ hinj,entropy_prod]
  have hfirst : FiniteLaw.fst T = FiniteLaw.map f (FiniteLaw.prod p q) := by
    simp only [T,FiniteLaw.fst,FiniteLaw.map_comp,Function.comp_def]
  have hsecond : FiniteLaw.snd T = q := by
    simpa only [T,FiniteLaw.snd,FiniteLaw.map_comp,Function.comp_def] using FiniteLaw.snd_prod p q
  have h := joint_subadditive T
  rw [hE,hfirst,hsecond] at h
  linarith

theorem differenceLaw_swap (p q : FiniteLaw ℚ) :
    differenceLaw q p = FiniteLaw.map (fun x : ℚ => -x) (differenceLaw p q) := by
  unfold differenceLaw
  rw [← prod_swap p q,FiniteLaw.map_comp,FiniteLaw.map_comp]
  congr 1
  funext z
  simp only [Function.comp_apply,Equiv.prodComm_apply,Prod.swap]
  ring

theorem entropy_difference_symmetric (p q : FiniteLaw ℚ) :
    entropy (differenceLaw p q) = entropy (differenceLaw q p) := by
  rw [differenceLaw_swap,entropy_map_of_injective _ _ neg_injective]

theorem entropy_difference_ge_left (p q : FiniteLaw ℚ) : entropy p ≤ entropy (differenceLaw p q) :=
  entropy_independent_map_ge_left p q _ (by intro y x x' h; dsimp at h; linarith)

theorem entropy_difference_ge_right (p q : FiniteLaw ℚ) : entropy q ≤ entropy (differenceLaw p q) := by
  rw [entropy_difference_symmetric]
  exact entropy_difference_ge_left q p

theorem distance_nonneg (p q : FiniteLaw ℚ) : 0 ≤ distance p q := by
  have h1 := entropy_difference_ge_left p q
  have h2 := entropy_difference_ge_right p q
  unfold distance
  linarith

theorem distance_symmetric (p q : FiniteLaw ℚ) : distance p q = distance q p := by
  unfold distance
  rw [entropy_difference_symmetric]
  ring

theorem entropy_distance_bound (p q : FiniteLaw ℚ) : |entropy p-entropy q| ≤ 2*distance p q := by
  have h1 := entropy_difference_ge_left p q
  have h2 := entropy_difference_ge_right p q
  unfold distance
  apply abs_le.mpr
  constructor <;> linarith

theorem triple_first_last {α β γ : Type*} (p : FiniteLaw α) (r : FiniteLaw β) (q : FiniteLaw γ) :
    FiniteLaw.map (fun z : (α × β) × γ => (z.1.1,z.2)) (FiniteLaw.prod (FiniteLaw.prod p r) q) =
      FiniteLaw.prod p q := by
  have h := map_prod (FiniteLaw.prod p r) q Prod.fst id
  have hf : FiniteLaw.map Prod.fst (FiniteLaw.prod p r) = p := FiniteLaw.fst_prod p r
  rw [hf,FiniteLaw.map_id] at h
  have he : Prod.map (Prod.fst : α × β → α) (id : γ → γ) =
      (fun z : (α × β) × γ => (z.1.1,z.2)) := by funext z; rfl
  rw [he] at h
  exact h

theorem triple_last_second {α β γ : Type*} (p : FiniteLaw α) (r : FiniteLaw β) (q : FiniteLaw γ) :
    FiniteLaw.map (fun z : (α × β) × γ => (z.2,z.1.2)) (FiniteLaw.prod (FiniteLaw.prod p r) q) =
      FiniteLaw.prod q r := by
  have h := map_prod (FiniteLaw.prod p r) q Prod.snd id
  have hs : FiniteLaw.map Prod.snd (FiniteLaw.prod p r) = r := FiniteLaw.snd_prod p r
  rw [hs,FiniteLaw.map_id] at h
  calc
    _ = FiniteLaw.map (Equiv.prodComm β γ)
        (FiniteLaw.map (Prod.map Prod.snd id) (FiniteLaw.prod (FiniteLaw.prod p r) q)) := by
      rw [FiniteLaw.map_comp]
      rfl
    _ = FiniteLaw.map (Equiv.prodComm β γ) (FiniteLaw.prod r q) := by rw [h]
    _ = _ := prod_swap r q

theorem distance_triangle (p q r : FiniteLaw ℚ) : distance p r ≤ distance p q+distance q r := by
  have h := improved_triangle (FiniteLaw.prod p r) q
  have hU : FiniteLaw.map (fun z : (ℚ × ℚ) × ℚ => z.1.1-z.2)
      (FiniteLaw.prod (FiniteLaw.prod p r) q) = differenceLaw p q := by
    unfold differenceLaw
    rw [← triple_first_last p r q,FiniteLaw.map_comp]
    rfl
  have hV : FiniteLaw.map (fun z : (ℚ × ℚ) × ℚ => z.2-z.1.2)
      (FiniteLaw.prod (FiniteLaw.prod p r) q) = differenceLaw q r := by
    unfold differenceLaw
    rw [← triple_last_second p r q,FiniteLaw.map_comp]
    rfl
  rw [hU,hV] at h
  change entropy (differenceLaw p r)+entropy q ≤ entropy (differenceLaw p q)+entropy (differenceLaw q r) at h
  unfold distance
  linarith

end SumDifference.Ruzsa
namespace SumDifference.Ruzsa
open Foundations.Entropy Foundations.Entropy.FiniteLaw

def swapSecondThird (α β γ : Type*) : ((α × β) × γ) ≃ ((α × γ) × β) where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_swapSecondThird {α β γ : Type*} (p : FiniteLaw α)
    (q : FiniteLaw β) (r : FiniteLaw γ) :
    FiniteLaw.map (swapSecondThird α β γ) (FiniteLaw.prod (FiniteLaw.prod p q) r) =
      FiniteLaw.prod (FiniteLaw.prod p r) q := by
  apply FiniteLaw.ext_mass
  intro z
  rw [mass_map_equiv]
  simp only [FiniteLaw.mass_prod]
  change (p.mass z.1.1*q.mass z.2)*r.mass z.1.2 = (p.mass z.1.1*r.mass z.1.2)*q.mass z.2
  ring

def sumLaw (p q : FiniteLaw ℚ) := FiniteLaw.map (fun z : ℚ × ℚ => z.1+z.2) (FiniteLaw.prod p q)

theorem kvm_pair_entropy (p q r : FiniteLaw ℚ) :
    entropy (FiniteLaw.map (fun z : (ℚ × ℚ) × ℚ => (z.1.1+z.1.2,z.1.1+z.1.2+z.2))
      (FiniteLaw.prod (FiniteLaw.prod p q) r)) = entropy (sumLaw p q)+entropy r := by
  have hi : Function.Injective (fun z : ℚ × ℚ => (z.1,z.1+z.2)) := by
    intro x y he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp at h1 h2
    apply Prod.ext h1
    linarith
  have he : FiniteLaw.map (fun z : (ℚ × ℚ) × ℚ => (z.1.1+z.1.2,z.1.1+z.1.2+z.2))
      (FiniteLaw.prod (FiniteLaw.prod p q) r) =
    FiniteLaw.map (fun z : ℚ × ℚ => (z.1,z.1+z.2)) (FiniteLaw.prod (sumLaw p q) r) := by
    unfold sumLaw
    have hm := map_prod (FiniteLaw.prod p q) r (fun z : ℚ × ℚ => z.1+z.2) id
    rw [FiniteLaw.map_id] at hm
    rw [← hm,FiniteLaw.map_comp]
    rfl
  rw [he,entropy_map_of_injective _ _ hi,entropy_prod]

theorem kvm (p q r : FiniteLaw ℚ) :
    entropy (sumLaw (sumLaw p q) r)+entropy p ≤ entropy (sumLaw p q)+entropy (sumLaw p r) := by
  let T := FiniteLaw.prod (FiniteLaw.prod p q) r
  let F : (ℚ × ℚ) × ℚ → (ℚ × ℚ) × ℚ := fun z =>
    ((z.1.1+z.1.2,z.1.1+z.2),z.1.1+z.1.2+z.2)
  have hi : Function.Injective F := by
    intro x y he
    have h1 := congrArg (fun z : (ℚ × ℚ) × ℚ => z.1.1) he
    have h2 := congrArg (fun z : (ℚ × ℚ) × ℚ => z.1.2) he
    have h3 := congrArg (fun z : (ℚ × ℚ) × ℚ => z.2) he
    apply Prod.ext
    · apply Prod.ext <;> dsimp [F] at h1 h2 h3 <;> linarith
    · dsimp [F] at h1 h2 h3; linarith
  have h := submodularity (FiniteLaw.map F T)
  have hE : entropy (FiniteLaw.map F T) = entropy p+entropy q+entropy r := by
    rw [entropy_map_of_injective _ _ hi]
    simp only [T,entropy_prod]
  have hS : FiniteLaw.snd (FiniteLaw.map F T) = sumLaw (sumLaw p q) r := by
    unfold sumLaw
    have hm := map_prod (FiniteLaw.prod p q) r (fun z : ℚ × ℚ => z.1+z.2) id
    rw [FiniteLaw.map_id] at hm
    rw [← hm,FiniteLaw.map_comp]
    rw [FiniteLaw.snd,FiniteLaw.map_comp]
    rfl
  have hA : entropy (FiniteLaw.mapFirst Prod.fst (FiniteLaw.map F T)) = entropy (sumLaw p q)+entropy r := by
    simpa only [FiniteLaw.mapFirst,FiniteLaw.map_comp,Function.comp_def,T,F] using kvm_pair_entropy p q r
  have hB : entropy (FiniteLaw.mapFirst Prod.snd (FiniteLaw.map F T)) = entropy (sumLaw p r)+entropy q := by
    have he : FiniteLaw.mapFirst Prod.snd (FiniteLaw.map F T) =
      FiniteLaw.map (fun z : (ℚ × ℚ) × ℚ => (z.1.1+z.1.2,z.1.1+z.1.2+z.2))
        (FiniteLaw.prod (FiniteLaw.prod p r) q) := by
      rw [← prod_swapSecondThird p q r,FiniteLaw.map_comp]
      simp only [FiniteLaw.mapFirst,FiniteLaw.map_comp]
      congr 1
      funext z
      dsimp [F,swapSecondThird]
      ext <;> ring
    rw [he,kvm_pair_entropy]
  rw [hE,hS,hA,hB] at h
  linarith

end SumDifference.Ruzsa
