/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointGHZ

/-! Extracting a repeated strategy from consistent section data, and the
finite averaging estimate for the affine hash construction. -/
noncomputable section
open scoped Classical BigOperators
namespace SumDifference.EndpointGHZExtraction
open EndpointGHZ

private def hi {n} (x : Quads n) : Bits n := fun i => ((x i).val / 2 : ℕ)

private theorem low_add {n} (x y : Quads n) : low (x+y) = low x+low y := by
  funext i
  exact (by decide : ∀ a b : ZMod 4, (((a+b).val : ℕ) : ZMod 2) =
    (a.val : ZMod 2)+(b.val : ZMod 2)) (x i) (y i)

private theorem carry {n} (x y : Quads n) :
    hi x+hi y+hi (x+y)=low x*low y := by
  funext i
  exact (by decide : ∀ a b : ZMod 4, ((a.val/2 : ℕ) : ZMod 2)+
    ((b.val/2 : ℕ) : ZMod 2)+(((a+b).val/2 : ℕ) : ZMod 2) =
    (a.val : ZMod 2)*(b.val : ZMod 2)) (x i) (y i)

/-- Each occupied low question determines its quaternary row, and each
pair of low questions identifies the edge. Then all the edges can be won. -/
theorem exists_strategy {α : Type*} {n} (E : Finset α)
    (A B : α → Quads n)
    (sections : ∀ L ∈ ([A,B,fun e => A e+B e] : List (α → Quads n)),
      ∀ e ∈ E, ∀ e' ∈ E, low (L e)=low (L e') → L e=L e')
    (distinct : Set.InjOn (fun e => (low (A e),low (B e))) (E : Set α)) :
    ∃ t : Strategy n, E.card ≤ (wins t).card := by
  classical
  let answer (L : α → Quads n) (u : Bits n) :=
    if h : ∃ e ∈ E, low (L e)=u then hi (L h.choose) else 0
  have agree {L} (m : L ∈ ([A,B,fun e => A e+B e] : List (α → Quads n)))
      {e} (he : e ∈ E) : answer L (low (L e))=hi (L e) := by
    have ex : ∃ e' ∈ E, low (L e')=low (L e) := ⟨e,he,rfl⟩
    simp only [answer,dif_pos ex]
    rw [sections L m ex.choose ex.choose_spec.1 e he ex.choose_spec.2]
  let t : Strategy n := ⟨answer A,answer B,answer (fun e => A e+B e)⟩
  refine ⟨t,?_⟩
  rw [← Finset.card_image_of_injOn distinct]
  apply Finset.card_le_card
  intro xy hxy
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hxy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change answer A _+answer B _+answer (fun e => A e+B e) _=_
  rw [← low_add,agree (L:=A) (by simp) he,agree (L:=B) (by simp) he,
    agree (L:=fun e => A e+B e) (by simp) he]
  exact carry _ _

/-- A seed with a large collision-free class. For each edge at most L seeds
are bad. The tag may depend on both the seed and the edge. -/
theorem extract_hash_class {α σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (E : Finset α) (S : Finset σ) (U : Finset τ) (hs : S.Nonempty) (hu : U.Nonempty)
    (bad : α → Finset σ) (tag : σ → α → τ) (L : ℕ)
    (bound : ∀ e ∈ E, (bad e).card ≤ L)
    (mem : ∀ s ∈ S, ∀ e ∈ E, tag s e ∈ U) :
    ∃ s ∈ S, ∃ u ∈ U,
      E.card*(S.card-L) ≤ S.card*U.card*
        (E.filter (fun e => s ∉ bad e ∧ tag s e=u)).card := by
  classical
  let good (s : σ) := E.filter fun e => s ∉ bad e
  let count (z : σ×τ) := ((good z.1).filter fun e => tag z.1 e=z.2).card
  obtain ⟨⟨s,u⟩,hz,mx⟩ := (S×ˢU).exists_max_image count (hs.product hu)
  have ht (v : σ) (hv : v ∈ S) : (good v).card ≤ U.card*count (s,u) := by
    rw [mul_comm]
    apply Finset.card_le_mul_card_image_of_maps_to
      (s := good v) (f := tag v) (fun e he => mem v hv e (Finset.mem_filter.mp he).1)
    intro w hw
    exact mx (v,w) (Finset.mem_product.mpr ⟨hv,hw⟩)
  have per (e : α) (he : e ∈ E) : S.card-L ≤ (S.filter (fun s => s ∉ bad e)).card := by
    have eq := Finset.card_filter_add_card_filter_not (s := S) (fun s => s ∈ bad e)
    have le : (S.filter (fun s => s ∈ bad e)).card ≤ (bad e).card := by
      apply Finset.card_le_card
      exact fun x hx => (Finset.mem_filter.mp hx).2
    have := bound e he
    omega
  have change_order : (∑ e ∈ E, (S.filter fun s => s ∉ bad e).card) = ∑ s ∈ S, (good s).card := by
    simp only [good,Finset.card_filter]
    rw [Finset.sum_comm]
  refine ⟨s,(Finset.mem_product.mp hz).1,u,(Finset.mem_product.mp hz).2,?_⟩
  calc
    E.card*(S.card-L) = ∑ _ ∈ E, (S.card-L) := by simp
    _ ≤ _ := Finset.sum_le_sum per
    _ = _ := change_order
    _ ≤ ∑ _ ∈ S, U.card*count (s,u) := Finset.sum_le_sum ht
    _ = _ := by simp [count,good,Finset.filter_filter,mul_assoc]

end SumDifference.EndpointGHZExtraction
