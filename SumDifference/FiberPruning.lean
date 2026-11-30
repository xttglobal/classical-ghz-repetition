/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
noncomputable section
open scoped BigOperators Classical
namespace SumDifference.Homogenization

def verticalFiber {α β : Type*} [DecidableEq β] (G : Finset (α × β)) (y : β) : Finset (α × β) :=
  G.filter (fun z => z.2 = y)

def pruneSmallFibers {α β : Type*} [DecidableEq β] (H : Finset (α × β)) (κ : ℕ) : Finset (α × β) :=
  H.filter (fun z => κ ≤ 2*(verticalFiber H z.2).card)

theorem pruneSmallFibers_subset {α β : Type*} [DecidableEq β] (H : Finset (α × β)) (κ : ℕ) :
    pruneSmallFibers H κ ⊆ H := Finset.filter_subset _ _

theorem pruneSmallFibers_fiber {α β : Type*} [DecidableEq β] (H : Finset (α × β)) (κ : ℕ) (y : β)
    (hy : y ∈ (pruneSmallFibers H κ).image Prod.snd) :
    verticalFiber (pruneSmallFibers H κ) y = verticalFiber H y ∧
      κ ≤ 2*(verticalFiber H y).card := by
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hy
  have hb := (Finset.mem_filter.mp hz).2
  rw [he] at hb
  refine ⟨?_,hb⟩
  ext u
  simp only [verticalFiber,pruneSmallFibers,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hu,_⟩,huy⟩
    exact ⟨hu,huy⟩
  · rintro ⟨hu,huy⟩
    exact ⟨⟨hu,by simpa only [huy,verticalFiber] using hb⟩,huy⟩

/-- Pruning low surviving fibers loses at most half the original uniform
set, independently of how the retained vertices were selected. -/
theorem pruneSmallFibers_removed {α β : Type*} [DecidableEq β] (G H : Finset (α × β)) (κ : ℕ)
    (hHG : H ⊆ G) (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card = κ) :
    2*(H.filter (fun z => ¬ κ ≤ 2*(verticalFiber H z.2).card)).card ≤ G.card := by
  let D := H.filter (fun z => ¬ κ ≤ 2*(verticalFiber H z.2).card)
  have hD : D ⊆ G := (Finset.filter_subset _ _).trans hHG
  have hdcard := Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (s := D) (t := G.image Prod.snd)
    (fun z hz => Finset.mem_image.mpr ⟨z,hD hz,rfl⟩)
  have hgcard := Finset.card_eq_sum_card_image Prod.snd G
  change 2*D.card ≤ G.card
  rw [hdcard,hgcard,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  rw [show (G.filter (fun z => z.2 = y)).card = κ from hκ y hy]
  by_cases hb : κ ≤ 2*(verticalFiber H y).card
  · have he : D.filter (fun z => z.2 = y) = ∅ := by
      ext z
      simp only [D,Finset.mem_filter,Finset.notMem_empty,iff_false]
      rintro ⟨⟨_,hbad⟩,hzy⟩
      rw [hzy] at hbad
      exact hbad hb
    rw [he,Finset.card_empty,mul_zero]
    exact Nat.zero_le _
  · have he : D.filter (fun z => z.2 = y) = verticalFiber H y := by
      ext z
      simp only [D,verticalFiber,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz,_⟩,hzy⟩
        exact ⟨hz,hzy⟩
      · rintro ⟨hz,hzy⟩
        exact ⟨⟨hz,by simpa only [hzy,verticalFiber] using hb⟩,hzy⟩
    rw [he]
    exact (Nat.lt_of_not_ge hb).le

/-- A dense subset of a uniform-fiber set has a dense regularization with
an explicit lower bound on every surviving vertical fiber. -/
theorem pruneSmallFibers_dense {α β : Type*} [DecidableEq β] (G H : Finset (α × β)) (κ : ℕ)
    (hHG : H ⊆ G) (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card = κ)
    (hdense : 3*G.card ≤ 4*H.card) :
    4*(pruneSmallFibers H κ).card ≥ G.card ∧
      ∀ y ∈ (pruneSmallFibers H κ).image Prod.snd,
        κ ≤ 2*(verticalFiber (pruneSmallFibers H κ) y).card ∧
          (verticalFiber (pruneSmallFibers H κ) y).card ≤ κ := by
  have hr := pruneSmallFibers_removed G H κ hHG hκ
  have hc := Finset.card_filter_add_card_filter_not (s := H)
    (p := fun z => κ ≤ 2*(verticalFiber H z.2).card)
  refine ⟨by dsimp only [pruneSmallFibers]; omega,?_⟩
  intro y hy
  have hf := pruneSmallFibers_fiber H κ y hy
  refine ⟨by rw [hf.1]; exact hf.2,?_⟩
  have hyG : y ∈ G.image Prod.snd :=
    Finset.mem_of_subset (Finset.image_subset_image
      ((pruneSmallFibers_subset H κ).trans hHG)) hy
  rw [hf.1,← hκ y hyG]
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨hHG (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩

theorem card_le_image_snd_mul {α β : Type*} [DecidableEq β] (G : Finset (α × β)) (κ : ℕ)
    (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card ≤ κ) :
    G.card ≤ (G.image Prod.snd).card*κ := by
  rw [Finset.card_eq_sum_card_image Prod.snd G]
  calc
    _ ≤ ∑ _ ∈ G.image Prod.snd, κ := Finset.sum_le_sum hκ
    _ = _ := by simp

theorem card_eq_image_snd_mul {α β : Type*} [DecidableEq β] (G : Finset (α × β)) (κ : ℕ)
    (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card = κ) :
    G.card = (G.image Prod.snd).card*κ := by
  rw [Finset.card_eq_sum_card_image Prod.snd G]
  calc
    _ = ∑ _ ∈ G.image Prod.snd, κ := Finset.sum_congr rfl hκ
    _ = _ := by simp

/-- Regularization retains at least a quarter of the original number of
vertical fibers as well as a quarter of its vertices. -/
theorem pruneSmallFibers_image_dense {α β : Type*} [DecidableEq β] (G H : Finset (α × β)) (κ : ℕ)
    (hHG : H ⊆ G) (hκ : ∀ y ∈ G.image Prod.snd, (verticalFiber G y).card = κ)
    (hκpos : 0 < κ) (hdense : 3*G.card ≤ 4*H.card) :
    (G.image Prod.snd).card ≤ 4*((pruneSmallFibers H κ).image Prod.snd).card := by
  have hp := pruneSmallFibers_dense G H κ hHG hκ hdense
  have hc := card_le_image_snd_mul (pruneSmallFibers H κ) κ (fun y hy => (hp.2 y hy).2)
  have hg := card_eq_image_snd_mul G κ hκ
  have he : (G.image Prod.snd).card*κ ≤
      (4*((pruneSmallFibers H κ).image Prod.snd).card)*κ := by
    calc
      _ = G.card := hg.symm
      _ ≤ 4*(pruneSmallFibers H κ).card := hp.1
      _ ≤ 4*(((pruneSmallFibers H κ).image Prod.snd).card*κ) := Nat.mul_le_mul_left 4 hc
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right he hκpos

end SumDifference.Homogenization
