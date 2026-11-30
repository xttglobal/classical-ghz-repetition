/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointTaggedTransfer

/-! The ordinary classical exponent is sharp exactly when the weighted
finite-law inequality holds in every abelian group, with arbitrary torsion. -/
noncomputable section
open Foundations.Entropy Foundations.Entropy.FiniteLaw
open scoped Classical BigOperators
namespace SumDifference.EndpointAbelianTransfer
open Endpoint Endpoint.Subgroups EndpointTaggedTransfer Homogenization

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private def points (p : FiniteLaw (A×A)) : Finset A :=
  p.support.biUnion fun z => {z.1,z.2,z.1+z.2,z.1-z.2}

private theorem point_mem (p : FiniteLaw (A×A)) (z : A×A) (h : z ∈ p.support) :
    z.1 ∈ points p ∧ z.2 ∈ points p ∧ z.1+z.2 ∈ points p ∧ z.1-z.2 ∈ points p := by
  have mem (x : A) (hx : x ∈ ({z.1,z.2,z.1+z.2,z.1-z.2} : Finset A)) : x ∈ points p :=
    Finset.mem_biUnion.mpr ⟨z,h,hx⟩
  exact ⟨mem _ (by simp),mem _ (by simp),mem _ (by simp),mem _ (by simp)⟩

private theorem score_map (f : A →+ B) (p : FiniteLaw (A×A))
    (hf : Set.InjOn f (points p : Set A)) :
    pairScore (map (Prod.map f f) p) = pairScore p := by
  have jointInj : Set.InjOn (Prod.map f f) (p.support : Set _) := by
    intro x hx y hy h
    have xx := point_mem p x hx
    have yy := point_mem p y hy
    exact Prod.ext (hf xx.1 yy.1 (congrArg Prod.fst h)) (hf xx.2.1 yy.2.1 (congrArg Prod.snd h))
  have row (g : A×A → A) (j : B×B → B) (hj : j ∘ Prod.map f f = f ∘ g)
      (hg : ∀ z ∈ p.support, g z ∈ points p) :
      entropy (map j (map (Prod.map f f) p)) = entropy (map g p) := by
    rw [map_comp,hj,← map_comp]
    apply entropy_map_of_injOn
    apply hf.mono
    intro x hx
    simp only [Finset.mem_coe,support_map, Finset.mem_image] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact hg z hz
  rw [pairScore,pairScore,entropy_map_of_injOn _ _ jointInj]
  rw [row (fun z => z.1-z.2) _ (by funext z; simp) (fun z hz => (point_mem p z hz).2.2.2),
    row (fun z => z.1+z.2) _ (by funext z; simp) (fun z hz => (point_mem p z hz).2.2.1),
    row Prod.fst Prod.fst rfl (fun z hz => (point_mem p z hz).1),
    row Prod.snd Prod.snd rfl (fun z hz => (point_mem p z hz).2.1)]

private theorem valid_embedding (f : A →+ B) (hf : Function.Injective f) (h : Valid B) : Valid A :=
  fun p => (score_map f p hf.injOn) ▸ h (map (Prod.map f f) p)

private theorem valid_free (h : Valid ℤ) (n : ℕ) : Valid (Fin n → ℤ) := by
  intro p
  let rat (x : Fin n → ℤ) := fun i => (x i : ℚ)
  obtain ⟨b,hb⟩ := exists_integer_word_encoding n ((points p).image rat)
  let f : (Fin n → ℤ) →+ ℤ := AddMonoidHom.mk' (integerWordEncode b) (by
    intro x y; simp [integerWordEncode,mul_add,Finset.sum_add_distrib])
  have inj : Set.InjOn f (points p : Set _) := by
    intro x hx y hy he
    have eq := hb (Finset.mem_image_of_mem rat hx) (Finset.mem_image_of_mem rat hy) (by
      change rationalWordEncode b (fun i => (x i:ℚ)) = rationalWordEncode b (fun i => (y i:ℚ))
      rw [rationalWordEncode_cast,rationalWordEncode_cast]
      exact_mod_cast he)
    exact funext (fun i => Int.cast_injective (congrFun eq i))
  rw [← score_map f p inj]
  exact h _

private def WithFree (A : Type*) [AddCommGroup A] := ∀ n : ℕ, Valid (A × (Fin n → ℤ))

private theorem extend (h : WithFree A) (m : ℕ) [NeZero m] : WithFree (A×ZMod m) := by
  intro n
  let pre : ((A×(Fin n → ℤ))×ℤ) →+ (A×(Fin (n+1)→ℤ)) :=
    AddMonoidHom.mk' (fun z => (z.1.1,Fin.cons z.2 z.1.2)) (by
      intro z w; refine Prod.ext ?_ ?_; · rfl
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
  have preinj : Function.Injective pre := by
    intro x y he
    have h₁ := congrArg (fun z : A×(Fin (n+1)→ℤ) => z.1) he
    have h₂ (j : Fin (n+1)) := congrArg (fun z : A×(Fin (n+1)→ℤ) => z.2 j) he
    exact Prod.ext (Prod.ext h₁ (funext (fun j => h₂ j.succ))) (h₂ 0)
  let swap : ((A×ZMod m)×(Fin n→ℤ)) →+ ((A×(Fin n→ℤ))×ZMod m) :=
    AddMonoidHom.mk' (fun z => ((z.1.1,z.2),z.1.2)) (fun _ _ => rfl)
  have inj : Function.Injective swap := by
    rintro ⟨⟨a,r⟩,k⟩ ⟨⟨b,s⟩,l⟩ he
    change ((a,k),r) = ((b,l),s) at he
    cases he; rfl
  exact valid_embedding swap inj (reduce_integer_coordinate m (valid_embedding pre preinj (h (n+1))))

private theorem cyclic_products (h : Valid ℤ) (n : ℕ) (m : Fin n → ℕ) (hm : ∀ i, m i ≠ 0) :
    WithFree (∀ i, ZMod (m i)) := by
  induction n with
  | zero =>
    intro k
    apply valid_embedding (AddMonoidHom.snd (∀ i, ZMod (m i)) (Fin k → ℤ)) _ (valid_free h k)
    intro x y hxy
    exact Prod.ext (Subsingleton.elim _ _) hxy
  | succ n ih =>
    letI : NeZero (m 0) := ⟨hm 0⟩
    have tail := ih (fun i => m i.succ) (fun i => hm i.succ)
    have hnext := extend tail (m 0)
    intro k
    let f : ((∀ i, ZMod (m i)) × (Fin k→ℤ)) →+
        (((∀ i : Fin n, ZMod (m i.succ))× ZMod (m 0)) × (Fin k → ℤ)) :=
      AddMonoidHom.mk' (fun z => ((fun i => z.1 i.succ,z.1 0),z.2)) (fun _ _ => rfl)
    apply valid_embedding f _ (hnext k)
    intro x y he
    refine Prod.ext ?_ ?_
    swap
    · exact congrArg (fun z : (((∀ i : Fin n, ZMod (m i.succ))× ZMod (m 0)) × (Fin k → ℤ)) => z.2) he
    funext i
    exact Fin.cases (congrArg (fun z => z.1.2) he)
      (fun j => congrArg (fun z => z.1.1 j) he) i

private theorem valid_fg (h : Valid ℤ) [AddGroup.FG A] : Valid A := by
  classical
  obtain ⟨n,ι,hι,p,hp,e,⟨iso⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := A)
  let t := Fintype.equivFin ι
  let m (j : Fin (Fintype.card ι)) := p (t.symm j) ^ e (t.symm j)
  let f : A →+ ((∀ j, ZMod (m j)) × (Fin n → ℤ)) :=
    AddMonoidHom.mk' (fun x => (fun j => (iso x).2 (t.symm j), fun j => (iso x).1 j)) (by
      intro x y; rw [map_add]; rfl)
  have valid := cyclic_products h _ m (fun j => pow_ne_zero _ (hp _).ne_zero)
  apply valid_embedding f _ (valid n)
  intro x y he
  apply iso.injective
  apply Prod.ext
  · exact Finsupp.ext (congrFun (congrArg Prod.snd he))
  · ext i
    obtain ⟨j,rfl⟩ := t.symm.surjective i
    exact congrFun (congrArg Prod.fst he) j

/-- The sharp weighted inequality over the integers transfers to every abelian
group, including infinitely generated groups and arbitrary torsion. -/
theorem all_abelian_of_integer (h : Valid ℤ) : Valid A := by
  classical
  intro p
  let H := AddSubgroup.closure (points p : Set A)
  letI : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).2 ⟨points p,rfl⟩
  let restrict (a : A) : H := if ha : a ∈ H then ⟨a,ha⟩ else 0
  let P := map (Prod.map restrict restrict) p
  have restore : map (Prod.map H.subtype H.subtype) P = p := by
    unfold P
    rw [map_comp]
    apply Eq.trans _ (map_id p)
    apply FiniteLaw.map_congr
    intro x hx
    have hp := point_mem p x hx
    have h1 : x.1 ∈ H := AddSubgroup.subset_closure hp.1
    have h2 : x.2 ∈ H := AddSubgroup.subset_closure hp.2.1
    change ((restrict x.1 : A),(restrict x.2 : A)) = x
    simp [restrict,h1,h2]
  rw [← restore,score_map H.subtype P Subtype.val_injective.injOn]
  exact valid_fg h P

open Foundations.Entropy.RationalGL2 in
theorem all_abelian_of_classical_SD (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope))
    (sharp : SD standardInputs ((-1:ℚ):Slope) valid = beta) : Valid A := by
  apply all_abelian_of_integer
  exact EndpointCyclicTransfer.integer_iff_cyclic_two_powers.mpr
    ((EndpointCyclicTransfer.classical_SD_iff_cyclic_two_powers valid).mp sharp)

/-- If all three input projections have at most N points, ordinary differences
number at most N^β. The graph can lie in any abelian group. -/
theorem restricted_differences (h : Valid A) (P : Finset (A×A)) (N : ℕ)
    (hv : (P.image Prod.fst).card ≤ N) (hw : (P.image Prod.snd).card ≤ N)
    (hs : (P.image fun z => z.1+z.2).card ≤ N) :
    ((P.image fun z => z.1-z.2).card : ℝ) ≤ (N:ℝ)^beta := by
  classical
  by_cases hn : P.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using Real.rpow_nonneg (Nat.cast_nonneg N) beta
  let d (z : A×A) := z.1-z.2
  let D := P.image d
  obtain ⟨S,hS,hi,heq⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (P : Set (A×A)) D (f := d) (by intro x hx; exact Finset.mem_image.mp hx)
  have hcard : S.card = D.card := (Finset.card_image_of_injOn hi).symm.trans (congrArg Finset.card heq)
  have dpos : 0 < D.card := (hn.image d).card_pos
  have sn : S.Nonempty := Finset.card_pos.mp (hcard ▸ dpos)
  let p := uniform S sn
  have ent : entropy p = Real.log (D.card:ℝ) := by rw [entropy_uniform,hcard]
  have od : entropy (map d p) = entropy p := entropy_map_of_injOn _ _ (by simpa [p] using hi)
  have bounds (g : A×A → A) (hc : (P.image g).card ≤ N) :
      entropy (map g p) ≤ Real.log (N:ℝ) := by
    apply le_trans (entropy_le_log_card _ (P.image g) ?_)
    · exact Real.log_le_log (by exact_mod_cast (hn.image g).card_pos) (by exact_mod_cast hc)
    · intro z hz
      simp only [p,support_map,support_uniform,Finset.mem_image] at hz ⊢
      obtain ⟨x,hx,rfl⟩ := hz
      exact ⟨x,hS hx,rfl⟩
  have a := h p
  change score beta (entropy (map d p)) (entropy p) _ _ _ ≤ 0 at a
  rw [od,ent] at a
  unfold score at a
  have weight : 0 ≤ beta-4/3 := by linarith [beta_bounds.1]
  have sum := mul_le_mul_of_nonneg_left (bounds _ hs) weight
  have out : Real.log (D.card:ℝ) ≤ beta*Real.log N := by
    linarith [bounds _ hv,bounds _ hw]
  have npos : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (hn.image Prod.fst).card_pos hv
  change (D.card:ℝ) ≤ _
  rw [Real.rpow_def_of_pos npos,← Real.exp_log (show 0 < (D.card:ℝ) by exact_mod_cast dpos)]
  exact Real.exp_le_exp.mpr (by linarith)

open Foundations.Entropy.RationalGL2 in
/-- A strict graph violation over any abelian group strictly improves the
ordinary classical exponent over the rationals. -/
theorem graph_violation_improves_classical (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope))
    (P : Finset (A×A)) (N : ℕ) (hv : (P.image Prod.fst).card ≤ N)
    (hw : (P.image Prod.snd).card ≤ N) (hs : (P.image fun z => z.1+z.2).card ≤ N)
    (fail : (N:ℝ)^beta < ((P.image fun z => z.1-z.2).card:ℝ)) :
    beta < SD standardInputs ((-1:ℚ):Slope) valid := by
  apply lt_of_le_of_ne (GaussianLower.classical_ordinary_SD_lower valid)
  intro heq
  exact (not_lt_of_ge (restricted_differences (all_abelian_of_classical_SD valid heq.symm) P N hv hw hs)) fail
end SumDifference.EndpointAbelianTransfer
