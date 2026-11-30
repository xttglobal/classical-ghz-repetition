/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.QuantizerSelection
import SumDifference.FiberPruning
noncomputable section
open scoped BigOperators Classical
namespace SumDifference.Homogenization

def quantizedPair (p : ℕ) (θ : ℝ) (z : ℤ × ℤ) : ZMod p × ZMod p :=
  ((circleQuantizer p θ z.1 : ZMod p),(circleQuantizer p θ z.2 : ZMod p))

theorem circleQuantizer_cast_eq (p : ℕ) (hp : 0 < p) (θ : ℝ) (x y : ℤ)
    (h : (circleQuantizer p θ x : ZMod p) = (circleQuantizer p θ y : ZMod p)) :
    circleQuantizer p θ x = circleQuantizer p θ y := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  have hx := circleQuantizer_range p hp θ x
  have hy := circleQuantizer_range p hp θ y
  rwa [Int.emod_eq_of_lt hx.1 hx.2,Int.emod_eq_of_lt hy.1 hy.2] at h

theorem collisionFree_eq (p : ℕ) (θ : ℝ) (S : Finset ℤ) (x y : ℤ)
    (hx : collisionFree p θ S x) (hy : y ∈ S)
    (he : circleQuantizer p θ x = circleQuantizer p θ y) : x = y := by
  by_contra hn
  exact hx y (Finset.mem_erase.mpr ⟨Ne.symm hn,hy⟩) he.symm

theorem goodQuantizerSet_snd_eq (p : ℕ) (hp : 0 < p) (θ : ℝ)
    (G : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    (hu : u ∈ goodQuantizerSet p θ G) (hv : v ∈ G)
    (he : (quantizedPair p θ u).2 = (quantizedPair p θ v).2) : u.2 = v.2 := by
  have hfree := (Finset.mem_filter.mp hu).2.1
  exact collisionFree_eq p θ _ u.2 v.2 hfree
    (Finset.mem_image.mpr ⟨v,hv,rfl⟩) (circleQuantizer_cast_eq p hp θ _ _ he)

theorem goodQuantizerSet_injective (p : ℕ) (hp : 0 < p) (θ : ℝ)
    (G : Finset (ℤ × ℤ)) :
    Set.InjOn (quantizedPair p θ) (goodQuantizerSet p θ G) := by
  intro u hu v hv he
  have hy := goodQuantizerSet_snd_eq p hp θ G u v hu
    (Finset.mem_filter.mp hv).1 (congrArg Prod.snd he)
  have hvX : v.1 ∈ horizontalFiber G u.2 := by
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,hy.symm⟩,rfl⟩
  have hx := collisionFree_eq p θ _ u.1 v.1 (Finset.mem_filter.mp hu).2.2 hvX
    (circleQuantizer_cast_eq p hp θ _ _ (congrArg Prod.fst he))
  exact Prod.ext hx hy

/-- Quantization transports each retained vertical fiber exactly, because
its second coordinate cannot collide with any other original fiber. -/
theorem quantizedPairs_verticalFiber (p : ℕ) (hp : 0 < p) (θ : ℝ)
    (G P : Finset (ℤ × ℤ)) (hP : P ⊆ goodQuantizerSet p θ G)
    (u : ℤ × ℤ) (hu : u ∈ P) :
    verticalFiber (quantizedPairs p θ P) (quantizedPair p θ u).2 =
      (verticalFiber P u.2).image (quantizedPair p θ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzP,hzy⟩ := Finset.mem_filter.mp hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hzP
    have hvG := (Finset.mem_filter.mp (hP hv)).1
    have he := goodQuantizerSet_snd_eq p hp θ G u v (hP hu) hvG hzy.symm
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,he.symm⟩,rfl⟩
  · intro hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hvP,hvy⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,hvP,rfl⟩,by
      change (circleQuantizer p θ v.2 : ZMod p) = (circleQuantizer p θ u.2 : ZMod p)
      rw [hvy]⟩

theorem quantizedPairs_card_of_good (p : ℕ) (hp : 0 < p) (θ : ℝ)
    (G P : Finset (ℤ × ℤ)) (hP : P ⊆ goodQuantizerSet p θ G) :
    (quantizedPairs p θ P).card = P.card :=
  Finset.card_image_of_injOn ((goodQuantizerSet_injective p hp θ G).mono hP)

theorem quantizedPairs_fiber_card_of_good (p : ℕ) (hp : 0 < p) (θ : ℝ)
    (G P : Finset (ℤ × ℤ)) (hP : P ⊆ goodQuantizerSet p θ G)
    (u : ℤ × ℤ) (hu : u ∈ P) :
    (verticalFiber (quantizedPairs p θ P) (quantizedPair p θ u).2).card =
      (verticalFiber P u.2).card := by
  rw [quantizedPairs_verticalFiber p hp θ G P hP u hu]
  exact Finset.card_image_of_injOn ((goodQuantizerSet_injective p hp θ G).mono
    ((Finset.filter_subset _ _).trans hP))

theorem quantizedPairs_snd_card_of_good (p : ℕ) (hp : 0 < p) (θ : ℝ)
    (G P : Finset (ℤ × ℤ)) (hP : P ⊆ goodQuantizerSet p θ G) :
    ((quantizedPairs p θ P).image Prod.snd).card = (P.image Prod.snd).card := by
  have he : (quantizedPairs p θ P).image Prod.snd =
      (P.image Prod.snd).image (fun y => (circleQuantizer p θ y : ZMod p)) := by
    simp only [quantizedPairs,Finset.image_image,Function.comp_def]
  rw [he]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact goodQuantizerSet_snd_eq p hp θ G u v (hP hu)
    (Finset.mem_filter.mp (hP hv)).1 hxy

/-- A dense modular embedding with explicit two-sided surviving-fiber
bounds and a fixed-factor estimate for every integer row. -/
theorem exists_regular_modular_embedding (p : ℕ) (G : Finset (ℤ × ℤ)) (κ : ℕ)
    (hG : G.Nonempty) (hκpos : 0 < κ)
    (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card = κ)
    (hκN : κ ≤ (G.image Prod.snd).card) (hpN : 20*(G.image Prod.snd).card ≤ p) :
    ∃ H : Finset (ZMod p × ZMod p), H.Nonempty ∧
      G.card ≤ 4*H.card ∧ (G.image Prod.snd).card ≤ 4*(H.image Prod.snd).card ∧
      (∀ y ∈ H.image Prod.snd, κ ≤ 2*(verticalFiber H y).card ∧
        (verticalFiber H y).card ≤ κ) ∧
      ∀ a b : ℤ, (H.image (modularRow p a b)).card ≤
        (G.image (fun z => a*z.1+b*z.2)).card*(2*(a.natAbs+b.natAbs+1)+1) := by
  have hN : 0 < (G.image Prod.snd).card := Finset.card_pos.mpr (hG.image _)
  have hp : 0 < p := by omega
  obtain ⟨θ,hθ⟩ := exists_dense_goodQuantizerSet p G κ (by simpa only [verticalFiber] using hκ) hκN hG hpN
  let P := pruneSmallFibers (goodQuantizerSet p θ G) κ
  have hgoodG : goodQuantizerSet p θ G ⊆ G := Finset.filter_subset _ _
  have hPG : P ⊆ goodQuantizerSet p θ G := pruneSmallFibers_subset _ _
  have hpr := pruneSmallFibers_dense G (goodQuantizerSet p θ G) κ hgoodG hκ hθ
  have hpy := pruneSmallFibers_image_dense G (goodQuantizerSet p θ G) κ hgoodG hκ hκpos hθ
  refine ⟨quantizedPairs p θ P,?_,?_,?_,?_,?_⟩
  · apply Finset.card_pos.mp
    rw [quantizedPairs_card_of_good p hp θ G P hPG]
    have hgpos := Finset.card_pos.mpr hG
    change 0 < P.card
    have hcard : G.card ≤ 4*P.card := hpr.1
    omega
  · rw [quantizedPairs_card_of_good p hp θ G P hPG]
    exact hpr.1
  · rw [quantizedPairs_snd_card_of_good p hp θ G P hPG]
    exact hpy
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    change κ ≤ 2*(verticalFiber (quantizedPairs p θ P) (quantizedPair p θ u).2).card ∧ _
    change κ ≤ 2*(verticalFiber (quantizedPairs p θ P) (quantizedPair p θ u).2).card ∧
      (verticalFiber (quantizedPairs p θ P) (quantizedPair p θ u).2).card ≤ κ
    rw [quantizedPairs_fiber_card_of_good p hp θ G P hPG u hu]
    exact hpr.2 u.2 (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
  · intro a b
    calc
      _ ≤ ((quantizedPairs p θ G).image (modularRow p a b)).card := by
        apply Finset.card_le_card
        exact Finset.image_subset_image (Finset.image_subset_image (hPG.trans hgoodG))
      _ ≤ _ := quantizedPairs_row_card p θ a b G

/-- Every nonzero-leading integer row is injective on one vertical fiber. -/
theorem uniformFiber_card_le_integerRow_card (G : Finset (ℤ × ℤ)) (κ : ℕ)
    (hG : G.Nonempty) (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card = κ)
    (a b : ℤ) (ha : a ≠ 0) :
    κ ≤ (G.image (fun z => a*z.1+b*z.2)).card := by
  obtain ⟨z,hz⟩ := hG
  let S := verticalFiber G z.2
  have hi : Set.InjOn (fun u : ℤ × ℤ => a*u.1+b*u.2) S := by
    intro u hu v hv he
    have huy := (Finset.mem_filter.mp hu).2
    have hvy := (Finset.mem_filter.mp hv).2
    change a*u.1+b*u.2 = a*v.1+b*v.2 at he
    rw [huy,hvy] at he
    exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel he)) (huy.trans hvy.symm)
  calc
    κ = S.card := (hκ z.2 (Finset.mem_image.mpr ⟨z,hz,rfl⟩)).symm
    _ = (S.image (fun u => a*u.1+b*u.2)).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

/-- Bertrand's theorem chooses a prime within a fixed factor of the number
of original fibers. -/
theorem exists_regular_prime_embedding (G : Finset (ℤ × ℤ)) (κ : ℕ)
    (hG : G.Nonempty) (hκpos : 0 < κ)
    (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card = κ)
    (hκN : κ ≤ (G.image Prod.snd).card) :
    ∃ (p : ℕ) (H : Finset (ZMod p × ZMod p)), Nat.Prime p ∧
      20*(G.image Prod.snd).card < p ∧ p ≤ 40*(G.image Prod.snd).card ∧
      H.Nonempty ∧ G.card ≤ 4*H.card ∧
      (G.image Prod.snd).card ≤ 4*(H.image Prod.snd).card ∧
      (∀ y ∈ H.image Prod.snd, κ ≤ 2*(verticalFiber H y).card ∧
        (verticalFiber H y).card ≤ κ) ∧
      ∀ a b : ℤ, (H.image (modularRow p a b)).card ≤
        (G.image (fun z => a*z.1+b*z.2)).card*(2*(a.natAbs+b.natAbs+1)+1) := by
  have hN := Finset.card_pos.mpr (hG.image Prod.snd)
  obtain ⟨p,hprime,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul
    (20*(G.image Prod.snd).card) (by omega)
  obtain ⟨H,hH⟩ := exists_regular_modular_embedding p G κ hG hκpos hκ hκN hlo.le
  refine ⟨p,H,hprime,hlo,?_,hH⟩
  omega

end SumDifference.Homogenization
