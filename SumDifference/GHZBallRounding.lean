/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZBall
import SumDifference.GHZRate

noncomputable section
open scoped Classical BigOperators
open Finset
namespace SumDifference.GHZBallRounding
open EndpointGHZ GHZLinearHash

/-- Ordered integer pairs whose entries and sum belong to the support. -/
def triples {n} (S : Finset (Word n)) : Finset (Word n × Word n) :=
  (S ×ˢ S).filter (fun e => e.1+e.2 ∈ S)

/-- Retaining one word per key preserves at least the sum of the weights
divided by the sizes of their respective buckets. -/
theorem round_row {α β γ : Type*} [Fintype β] [Nonempty γ] [DecidableEq γ]
    (E : Finset α) (key : α → β) (value : α → γ) (B : β → Finset γ)
    (mem : ∀ e ∈ E, value e ∈ B (key e)) (w : α → ℝ) :
    ∃ sel : β → γ,
      ∑ e ∈ E, w e / ((B (key e)).card : ℝ) ≤
        ∑ e ∈ E.filter (fun e => value e = sel (key e)), w e := by
  classical
  let F (r : β) := E.filter (fun e => key e=r)
  let A (r : β) (y : γ) := ∑ e ∈ (F r).filter (fun e => value e=y), w e
  have choose (r : β) : ∃ y : γ, (∑ e ∈ F r, w e) / (B r).card ≤ A r y := by
    by_cases hr : (B r).Nonempty
    · obtain ⟨y,hy,hmax⟩ := (B r).exists_max_image (A r) hr
      refine ⟨y,(div_le_iff₀ (by exact_mod_cast card_pos.mpr hr)).2 ?_⟩
      have maps (e) (he : e ∈ F r) : value e ∈ B r := by
        obtain ⟨h,eq⟩ := mem_filter.mp he
        rw [←eq]; exact mem e h
      calc
        _ = ∑ u ∈ B r, A r u := (sum_fiberwise_of_maps_to maps w).symm
        _ ≤ ∑ _u ∈ B r, A r y := sum_le_sum hmax
        _ = _ := by simp [mul_comm]
    · have empty : F r=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨h,eq⟩ := mem_filter.mp he
        exact hr ⟨value e,eq ▸ mem e h⟩
      exact ⟨Classical.ofNonempty,by simp [empty,A]⟩
  choose sel hs using choose
  refine ⟨sel,?_⟩
  rw [←sum_fiberwise E key (fun e => w e / ((B (key e)).card:ℝ)),
      ←sum_fiberwise (E.filter (fun e => value e=sel (key e))) key w]
  apply sum_le_sum
  intro r _
  calc
    _ = (∑ e ∈ F r, w e) / (B r).card := by
      rw [sum_div]; apply sum_congr rfl
      intro e he; rw [(mem_filter.mp he).2]
    _ ≤ A r (sel r) := hs r
    _ = _ := by
      apply sum_congr _ (fun _ _ => rfl)
      ext e
      simp only [F,mem_filter]
      aesop

private theorem selected_le_W {n} (E : Finset (Word n × Word n))
    (selA selB selC : Bits n → Word n)
    (ha : ∀ e ∈ E, e.1=selA (parity e.1))
    (hb : ∀ e ∈ E, e.2=selB (parity e.2))
    (hc : ∀ e ∈ E, e.1+e.2=selC (parity (e.1+e.2))) :
    E.card ≤ GHZRate.W n := by
  let A := fun e : Word n × Word n => quad e.1
  let B := fun e : Word n × Word n => quad e.2
  have sections : ∀ L ∈ ([A,B,fun e => A e+B e] : List _),
      ∀ e ∈ E, ∀ e' ∈ E, low (L e)=low (L e') → L e=L e' := by
    intro L hL e he e' he' eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
    rcases hL with rfl|rfl|rfl
    · exact congrArg quad ((ha e he).trans ((congrArg selA eq).trans (ha e' he').symm))
    · exact congrArg quad ((hb e he).trans ((congrArg selB eq).trans (hb e' he').symm))
    · change low (quad e.1+quad e.2)=low (quad e'.1+quad e'.2) at eq
      change quad e.1+quad e.2=quad e'.1+quad e'.2
      rw [←quad_add,←quad_add] at eq ⊢
      exact congrArg quad ((hc e he).trans ((congrArg selC eq).trans (hc e' he').symm))
  have inj : Set.InjOn (fun e => (low (A e),low (B e))) (E : Set _) := by
    intro e he e' he' eq
    exact Prod.ext ((ha e he).trans ((congrArg selA (congrArg Prod.fst eq)).trans (ha e' he').symm))
      ((hb e he).trans ((congrArg selB (congrArg Prod.snd eq)).trans (hb e' he').symm))
  obtain ⟨t,ht⟩ := EndpointGHZExtraction.exists_strategy E A B sections inj
  exact ht.trans (GHZRate.card_le_W t)

/-- With the three rows in prescribed bucket families, the sum of inverse
occupancy products is bounded by the win count of some strategy. -/
private theorem class_weight {n} (E : Finset (Word n × Word n))
    (A B C : Bits n → Finset (Word n))
    (ha : ∀ e ∈ E, e.1 ∈ A (parity e.1))
    (hb : ∀ e ∈ E, e.2 ∈ B (parity e.2))
    (hc : ∀ e ∈ E, e.1+e.2 ∈ C (parity (e.1+e.2))) :
    (∑ e ∈ E, (((A (parity e.1)).card:ℝ)*(B (parity e.2)).card*
      (C (parity (e.1+e.2))).card)⁻¹) ≤ GHZRate.W n := by
  classical
  let a := fun e : Word n × Word n => parity e.1
  let b := fun e : Word n × Word n => parity e.2
  let c := fun e : Word n × Word n => parity (e.1+e.2)
  let last := fun e => (1:ℝ)/(C (c e)).card
  obtain ⟨f,hf⟩ := round_row E a Prod.fst A ha (fun e => last e/(B (b e)).card)
  let F := E.filter (fun e => e.1=f (a e))
  have Fsub : F ⊆ E := filter_subset ..
  obtain ⟨g,hg⟩ := round_row F b Prod.snd B (fun e he => hb e (Fsub he)) last
  let G := F.filter (fun e => e.2=g (b e))
  have Gsub : G ⊆ F := filter_subset ..
  obtain ⟨h,hh⟩ := round_row G c (fun e => e.1+e.2) C
    (fun e he => hc e (Fsub (Gsub he))) (fun _ => (1:ℝ))
  let H := G.filter (fun e => e.1+e.2=h (c e))
  have Hsub : H ⊆ G := filter_subset ..
  have eqw : ∀ e ∈ E,
      (((A (parity e.1)).card:ℝ)*(B (parity e.2)).card*(C (parity (e.1+e.2))).card)⁻¹ =
      last e/(B (b e)).card/(A (a e)).card := by
    intro e _
    simp [last,a,b,c,div_eq_mul_inv,mul_assoc,mul_comm]
  rw [sum_congr rfl eqw]
  have count : H.card ≤ GHZRate.W n := selected_le_W H f g h
    (fun _ he => (mem_filter.mp (Gsub (Hsub he))).2)
    (fun _ he => (mem_filter.mp (Hsub he)).2)
    (fun _ he => (mem_filter.mp he).2)
  change (∑ e ∈ E, last e/(B (b e)).card/(A (a e)).card) ≤ _
  have fromLast : (∑ e ∈ G, last e) ≤ (H.card:ℝ) := by simpa [last,H] using hh
  have stageG : (∑ e ∈ G, last e) ≤ GHZRate.W n :=
    fromLast.trans (by exact_mod_cast count)
  have stageF := hg.trans (by simpa [G] using stageG)
  exact hf.trans (by simpa [F] using stageF)

abbrev Seed (n p : ℕ) := Fin n → ZMod p

def bucket {n p} (S : Finset (Word n)) (c : Seed n p) (z : ZMod p)
    (r : Bits n) : Finset (Word n) := S.filter fun x => parity x=r ∧ hash c x=z

def load {n p} (S : Finset (Word n)) (c : Seed n p) (x : Word n) : ℝ :=
  ((bucket S c (hash c x) (parity x)).card : ℕ)

private def weight {n p} (S : Finset (Word n)) (c : Seed n p) (e : Word n × Word n) : ℝ :=
  (load S c e.1 * load S c e.2 * load S c (e.1+e.2))⁻¹

private theorem one_seed {n p} [Fact p.Prime] (S : Finset (Word n)) (c : Seed n p) :
    (∑ e ∈ triples S, weight S c e) ≤ (p:ℝ)^2*GHZRate.W n := by
  classical
  let tag := fun e : Word n × Word n => (hash c e.1,hash c e.2)
  let F (t : ZMod p × ZMod p) := (triples S).filter (fun e => tag e=t)
  have each (t : ZMod p × ZMod p) : ∑ e ∈ F t, weight S c e ≤ GHZRate.W n := by
    have info (e) (he : e ∈ F t) :
        e.1 ∈ S ∧ e.2 ∈ S ∧ e.1+e.2 ∈ S ∧ hash c e.1=t.1 ∧ hash c e.2=t.2 := by
      obtain ⟨he,ht⟩ := mem_filter.mp he
      obtain ⟨hm,hs⟩ := mem_filter.mp he
      exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hs,congrArg Prod.fst ht,
        congrArg Prod.snd ht⟩
    have sumhash (e) (he : e ∈ F t) : hash c (e.1+e.2)=t.1+t.2 := by
      rw [hash_add,(info e he).2.2.2.1,(info e he).2.2.2.2]
    have bound := class_weight (F t) (bucket S c t.1) (bucket S c t.2) (bucket S c (t.1+t.2))
      (fun e he => mem_filter.mpr ⟨(info e he).1,rfl,(info e he).2.2.2.1⟩)
      (fun e he => mem_filter.mpr ⟨(info e he).2.1,rfl,(info e he).2.2.2.2⟩)
      (fun e he => mem_filter.mpr ⟨(info e he).2.2.1,rfl,sumhash e he⟩)
    refine le_trans (le_of_eq (sum_congr rfl (fun e he => ?_))) bound
    simp only [weight,load,(info e he).2.2.2.1,(info e he).2.2.2.2,sumhash e he]
  rw [←sum_fiberwise (triples S) tag (weight S c)]
  apply (sum_le_sum (fun t _ => each t)).trans
  simp [Fintype.card_prod,ZMod.card,pow_two]


private theorem one_triple {n p K} [Fact p.Prime] (S : Finset (Word n))
    (cap : ∀ r, (S.filter (fun y => parity y=r)).card ≤ K)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ j, (x j : ZMod p) ≠ (y j : ZMod p))
    (hK : 0<K) (e : Word n × Word n) (he : e ∈ triples S) :
    (Fintype.card (Seed n p):ℝ)*((p:ℝ)/(p+K-1)^3) ≤
      (∑ c : Seed n p, weight S c e)/(p:ℝ)^2 := by
  classical
  let x : Fin 3 → Word n := ![e.1,e.2,e.1+e.2]
  have xin (i) : x i ∈ S := by
    obtain ⟨hm,hs⟩ := mem_filter.mp he
    fin_cases i
    · exact (mem_product.mp hm).1
    · exact (mem_product.mp hm).2
    · exact hs
  let fibre (i : Fin 3) := S.filter (fun y => parity y=parity (x i))
  let F (i : Fin 3) := (fibre i).erase (x i)
  have member (i) : x i ∈ fibre i := mem_filter.mpr ⟨xin i,rfl⟩
  have size (i) : (F i).card ≤ K-1 := by
    change ((fibre i).erase _).card ≤ _
    rw [card_erase_of_mem (member i)]
    exact Nat.sub_le_sub_right (cap _) 1
  have separated (i) (y) (hy : y ∈ F i) : ∃ j, (y j : ZMod p) ≠ (x i j : ZMod p) :=
    sep y (mem_filter.mp (mem_of_mem_erase hy)).1 (x i) (xin i) (ne_of_mem_erase hy)
  have h := GHZBall.hash_survival x F size separated
  dsimp only at h
  have load_eq (i : Fin 3) (c : Seed n p) :
      1+(((F i).filter (fun y => hash c y=hash c (x i))).card:ℝ) = load S c (x i) := by
    have eqs : insert (x i) ((F i).filter (fun y => hash c y=hash c (x i))) =
        bucket S c (hash c (x i)) (parity (x i)) := by
      ext y
      by_cases hxy : y=x i
      · subst y; simp [bucket,xin]
      · simp [bucket,F,fibre,hxy, and_assoc]
    have hnot : x i ∉ (F i).filter (fun y => hash c y=hash c (x i)) := by simp [F]
    unfold load
    rw [← eqs,card_insert_of_notMem hnot]
    push_cast; ring
  simp_rw [load_eq] at h
  have castK : (p:ℝ)+(↑(K-1):ℝ)=p+K-1 := by
    rw [Nat.cast_sub (by omega : 1≤K)]; push_cast; ring
  rw [castK] at h
  exact h

/-- Rounding a single finite integer support into the repeated
classical game, with the sharp factor obtained from inverse bucket sizes. -/
theorem ball_rounding {n p K : ℕ} [Fact p.Prime] (S : Finset (Word n)) (hK : 0<K)
    (cap : ∀ r, (S.filter (fun y => parity y=r)).card ≤ K)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ j, (x j : ZMod p) ≠ (y j : ZMod p)) :
    (triples S).card*(p:ℝ)/(p+K-1)^3 ≤ (GHZRate.W n:ℝ) := by
  classical
  let N : ℝ := Fintype.card (Seed n p)
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have h1 := sum_le_sum (one_triple S cap sep hK)
  have h2 := sum_le_sum (s:=(univ:Finset (Seed n p))) (fun c _ => one_seed S c)
  have together :
      (triples S).card*(N*((p:ℝ)/(p+K-1)^3)) ≤ N*(GHZRate.W n) := by
    calc
      _ = ∑ _ ∈ triples S, N*((p:ℝ)/(p+K-1)^3) := by simp
      _ ≤ ∑ e ∈ triples S, (∑ c : Seed n p, weight S c e)/(p:ℝ)^2 := h1
      _ = (∑ c : Seed n p, ∑ e ∈ triples S, weight S c e)/(p:ℝ)^2 := by
        rw [←sum_div,sum_comm]
      _ ≤ (∑ _c : Seed n p, (p:ℝ)^2*GHZRate.W n)/(p:ℝ)^2 :=
        div_le_div_of_nonneg_right h2 (by positivity)
      _ = N*(GHZRate.W n) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        dsimp [N]; field_simp
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ = (triples S).card*(N*((p:ℝ)/(p+K-1)^3)) := by ring
    _ ≤ _ := together

/-- The coordinate-width hypothesis used for dilates of Euclidean balls. -/
theorem ball_rounding_of_width {n p K : ℕ} [Fact p.Prime]
    (S : Finset (Word n)) (hK : 0<K)
    (cap : ∀ r, (S.filter (fun y => parity y=r)).card ≤ K)
    (width : ∀ x ∈ S, ∀ y ∈ S, ∀ j, (y j-x j).natAbs < p) :
    (triples S).card*(p:ℝ)/(p+K-1)^3 ≤ (GHZRate.W n:ℝ) := by
  refine ball_rounding S hK cap ?_
  intro x hx y hy ne
  by_contra! eq
  apply ne
  funext j
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x j) (y j) p).mp (eq j)
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by simpa using width x hx y hy j)
  omega

end SumDifference.GHZBallRounding
