/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointGHZExtraction
import Mathlib.NumberTheory.Bertrand

/-! A single prime field, chosen just above the largest parity fibre, gives
a constant-factor finite packing bound with no asymptotic hash parameters. -/
noncomputable section
open scoped Classical BigOperators
open Finset
namespace SumDifference.GHZLinearHash
open EndpointGHZ EndpointGHZExtraction

abbrev Word (n : ℕ) := Fin n → ℤ
def quad {n} (x : Word n) : Quads n := fun i => (x i : ZMod 4)
def parity {n} (x : Word n) : Bits n := low (quad x)
def bit (x : ℤ) : ZMod 2 := ((x : ZMod 4).val : ZMod 2)
theorem parity_comp {n} (x : Word n) : parity x=bit ∘ x := rfl
theorem quad_add {n} (x y : Word n) : quad (x+y)=quad x+quad y := by
  funext i; exact Int.cast_add _ _

def hash {n p : ℕ} (c : Fin n → ZMod p) (x : Word n) : ZMod p :=
  ∑ i, c i * (x i : ZMod p)

theorem hash_add {n p : ℕ} (c : Fin n → ZMod p) (x y : Word n) :
    hash c (x+y)=hash c x+hash c y := by simp [hash,mul_add,sum_add_distrib]

theorem collision_count {n p : ℕ} [Fact p.Prime] {x y : Word n}
    (hne : ∃ i, (x i : ZMod p) ≠ (y i : ZMod p)) :
    (univ.filter (fun c : Fin n → ZMod p => hash c x=hash c y)).card*p =
      Fintype.card (Fin n → ZMod p) := by
  classical
  let f : (Fin n → ZMod p) →+ ZMod p := AddMonoidHom.mk'
    (fun c => hash c x-hash c y) (by
      intro c d; simp [hash,add_mul,sum_add_distrib]; abel)
  obtain ⟨j,hj⟩ := hne
  have onto : Function.Surjective f := by
    intro z
    refine ⟨fun i => if i=j then z/((x j : ZMod p)-(y j : ZMod p)) else 0,?_⟩
    change (∑ i : Fin n, (if i=j then _ else 0)*(x i : ZMod p)) -
      (∑ i : Fin n, (if i=j then _ else 0)*(y i : ZMod p))=z
    simp [ite_mul,← mul_sub,sub_ne_zero.mpr hj]
  have eq (z : ZMod p) := AddMonoidHom.card_fiber_eq_of_mem_range f (onto z) (onto 0)
  have count := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n → ZMod p))) (t := (univ : Finset (ZMod p)))
    (f := ⇑f) (fun _ _ => mem_univ _)
  simp only [eq,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at count
  simpa [f,sub_eq_zero,mul_comm] using count.symm

def fibres {α} {n} (E : Finset α) (row : α → Word n) (e : α) :=
  ((E.image row).filter fun y => parity y=parity (row e))

/-- The three occupied row fibres of an edge have size at most K, and
the row letters are distinguished in the prime field. -/
theorem pack {α : Type*} {n p K : ℕ} [Fact p.Prime] (E : Finset α)
    (row : Fin 3 → α → Word n) (sumrow : ∀ e, row 2 e=row 0 e+row 1 e)
    (inj : Set.InjOn (fun e => (row 0 e,row 1 e)) (E : Set α))
    (size : ∀ i e, e ∈ E → (fibres E (row i) e).card ≤ K)
    (sep : ∀ i e, e ∈ E → ∀ y ∈ fibres E (row i) e, y ≠ row i e →
      ∃ j, (y j : ZMod p) ≠ (row i e j : ZMod p))
    (large : 6*K≤p) :
    ∃ t : Strategy n, E.card ≤ 2*p^2*(wins t).card := by
  classical
  let S := (univ : Finset (Fin n → ZMod p))
  let badrow (e : α) (i : Fin 3) := ((fibres E (row i) e).erase (row i e)).biUnion
    (fun y => S.filter (fun c => hash c y=hash c (row i e)))
  let bad (e : α) := univ.biUnion (badrow e)
  let k := S.card / p
  have hp : 0<p := (Fact.out : p.Prime).pos
  have cardrow (e : α) (he : e ∈ E) (i : Fin 3) : (badrow e i).card ≤ K*k := by
    apply (card_biUnion_le_card_mul _ _ k ?_).trans
    · exact Nat.mul_le_mul_right _ ((card_erase_le ..).trans (size i e he))
    · intro y hy
      have cc := collision_count (sep i e he y (mem_of_mem_erase hy) (ne_of_mem_erase hy))
      change _ ≤ S.card/p
      apply Nat.le_div_iff_mul_le hp |>.mpr
      simpa [S] using cc.le
  have cardbad (e : α) (he : e ∈ E) : (bad e).card ≤ 3*(K*k) := by
    simpa [bad] using card_biUnion_le_card_mul (univ : Finset (Fin 3)) (badrow e)
      (K*k) (fun i _ => cardrow e he i)
  let tag (c : Fin n → ZMod p) (e : α) := (hash c (row 0 e),hash c (row 1 e))
  obtain ⟨c,_,z,_,hc⟩ := extract_hash_class E S (univ : Finset (ZMod p × ZMod p))
    univ_nonempty univ_nonempty bad tag _ cardbad (fun _ _ _ _ => mem_univ _)
  let F := E.filter (fun e => c ∉ bad e ∧ tag c e=z)
  have agree (i : Fin 3) {e e' : α} (he : e ∈ F) (he' : e' ∈ F)
      (same : parity (row i e)=parity (row i e')) : row i e=row i e' := by
    obtain ⟨ee,nb,te⟩ := mem_filter.mp he
    obtain ⟨ee',_,te'⟩ := mem_filter.mp he'
    have ta := te.trans te'.symm
    have h0 := congrArg Prod.fst ta
    have h1 := congrArg Prod.snd ta
    change hash c (row 0 e)=hash c (row 0 e') at h0
    change hash c (row 1 e)=hash c (row 1 e') at h1
    have hi : hash c (row i e)=hash c (row i e') := by
      fin_cases i
      · exact h0
      · exact h1
      · change hash c (row 2 e)=hash c (row 2 e')
        rw [sumrow,sumrow,hash_add,hash_add,h0,h1]
    by_contra ne
    apply nb
    apply mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    apply mem_biUnion.mpr ⟨row i e',mem_erase.mpr ⟨Ne.symm ne,?_⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem _ ee',same.symm⟩
    · exact mem_filter.mpr ⟨mem_univ _,hi.symm⟩
  let A := fun e => quad (row 0 e)
  let B := fun e => quad (row 1 e)
  have sums (e : α) : A e+B e=quad (row 2 e) := by rw [sumrow,quad_add]
  have taginj : Set.InjOn (fun e => (low (A e),low (B e))) (F : Set α) := by
    intro e he e' he' eq
    exact inj (mem_filter.mp he).1 (mem_filter.mp he').1
      (Prod.ext (agree 0 he he' (congrArg Prod.fst eq)) (agree 1 he he' (congrArg Prod.snd eq)))
  obtain ⟨t,ht⟩ := exists_strategy F A B (by
    intro L hL e he e' he' eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
    rcases hL with rfl|rfl|rfl
    · exact congrArg quad (agree 0 he he' eq)
    · exact congrArg quad (agree 1 he he' eq)
    · simp only [sums] at eq ⊢
      exact congrArg quad (agree 2 he he' eq)) taginj
  have hk : 6*K*k ≤ S.card := (Nat.mul_le_mul_right k large).trans
    (by simpa [k,mul_comm] using Nat.div_mul_le_self S.card p)
  rw [Nat.mul_assoc] at hk
  have half : S.card ≤ 2*(S.card-3*(K*k)) := by omega
  have spos : 0<S.card := univ_nonempty.card_pos
  have hq : (univ : Finset (ZMod p × ZMod p)).card = p^2 := by simp [sq]
  rw [hq] at hc
  change _ ≤ S.card*p^2*F.card at hc
  refine ⟨t,Nat.le_of_mul_le_mul_left ?_ spos⟩
  calc
    S.card*E.card ≤ 2*(E.card*(S.card-3*(K*k))) := by
      simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right E.card half
    _ ≤ 2*(S.card*p^2*F.card) := Nat.mul_le_mul_left _ hc
    _ = S.card*(2*p^2*F.card) := by ring
    _ ≤ S.card*(2*p^2*(wins t).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)

end SumDifference.GHZLinearHash
