/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-! The rank distribution of symmetric affine matrix pencils over the binary field. -/

open Finset
open scoped BigOperators

namespace SumDifference.GHZQuadraticPencil

abbrev F₂ := ZMod 2

private theorem binary_cases (a : F₂) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem binary_add_self (a : F₂) : a + a = 0 := by
  rcases binary_cases a with rfl | rfl
  · exact zero_add 0
  · decide

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Degree

variable {X ι : Type*}

/-- The squarefree monomial in the specified cube coordinates. -/
def monomial (coords : X → ι → F₂) (s : Finset ι) : X → F₂ :=
  fun x => ∏ i ∈ s, coords x i

/-- The span of the restricted squarefree monomials through the specified degree. -/
def degreeLE (coords : X → ι → F₂) (d : ℕ) : Submodule F₂ (X → F₂) :=
  Submodule.span F₂ (Set.range fun s : {s : Finset ι // s.card ≤ d} => monomial coords s)

theorem monomial_mem_degreeLE (coords : X → ι → F₂) {s : Finset ι} {d : ℕ} (h : s.card ≤ d) :
    monomial coords s ∈ degreeLE coords d :=
  Submodule.subset_span ⟨⟨s, h⟩, rfl⟩

theorem degreeLE_mono (coords : X → ι → F₂) {d e : ℕ} (h : d ≤ e) :
    degreeLE coords d ≤ degreeLE coords e :=
  Submodule.span_le.mpr (by
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    exact monomial_mem_degreeLE coords (hs.trans h))

private theorem degreeLE_one (coords : X → ι → F₂) (d : ℕ) :
    (1 : X → F₂) ∈ degreeLE coords d := by
  have h : monomial coords ∅ = 1 := by funext x; simp [monomial]
  rw [← h]
  exact monomial_mem_degreeLE coords (by simp)

private theorem degreeLE_const (coords : X → ι → F₂) (c : F₂) (d : ℕ) :
    (fun _ => c) ∈ degreeLE coords d := by
  simpa [Pi.smul_def] using (degreeLE coords d).smul_mem c (degreeLE_one coords d)

private theorem degreeLE_coord (coords : X → ι → F₂) (i : ι) :
    (fun x => coords x i) ∈ degreeLE coords 1 := by
  have h : monomial coords {i} = (fun x => coords x i) := by funext x; simp [monomial]
  rw [← h]
  exact monomial_mem_degreeLE coords (by simp)

variable [DecidableEq ι]

private theorem monomial_mul_monomial (coords : X → ι → F₂) (s t : Finset ι) :
    monomial coords s * monomial coords t = monomial coords (s ∪ t) := by
  funext x
  simp only [Pi.mul_apply, monomial]
  calc
    (∏ i ∈ s, coords x i) * ∏ i ∈ t, coords x i =
        (∏ i ∈ s ∪ t, coords x i) * ∏ i ∈ s ∩ t, coords x i :=
      Finset.prod_union_inter.symm
    _ = ∏ i ∈ s ∪ t, coords x i := by
      by_cases ht : ∀ i ∈ s ∩ t, coords x i = 1
      · rw [Finset.prod_eq_one ht, mul_one]
      · push Not at ht
        obtain ⟨i, hi, hxi⟩ := ht
        have hz : coords x i = 0 := (binary_cases _).resolve_right hxi
        rw [Finset.prod_eq_zero (Finset.mem_union_left _ (Finset.mem_inter.mp hi).1) hz,
          zero_mul]

private theorem degreeLE_mul (coords : X → ι → F₂) {f g : X → F₂} {d e : ℕ}
    (hf : f ∈ degreeLE coords d) (hg : g ∈ degreeLE coords e) :
    f * g ∈ degreeLE coords (d + e) := by
  revert g hg
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨s, hs⟩, rfl⟩ := hf
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨⟨t, ht⟩, rfl⟩ := hg
      rw [monomial_mul_monomial]
      exact monomial_mem_degreeLE coords ((Finset.card_union_le s t).trans (Nat.add_le_add hs ht))
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using (degreeLE coords (d + e)).add_mem hy hz
    | smul a y _ hy => simpa only [mul_smul_comm] using (degreeLE coords (d + e)).smul_mem a hy
  | zero => intro g _; simp
  | add y z _ _ hy hz =>
    intro g hg
    simpa only [add_mul] using (degreeLE coords (d + e)).add_mem (hy hg) (hz hg)
  | smul a y _ hy =>
    intro g hg
    simpa only [smul_mul_assoc] using (degreeLE coords (d + e)).smul_mem a (hy hg)

private theorem degreeLE_prod {J : Type*} (coords : X → ι → F₂) (s : Finset J)
    (f : J → X → F₂) (hf : ∀ j ∈ s, f j ∈ degreeLE coords 1) :
    (∏ j ∈ s, f j) ∈ degreeLE coords s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degreeLE_one coords 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_comm]
    exact degreeLE_mul coords (hf j (mem_insert_self _ _))
      (ih fun k hk => hf k (mem_insert_of_mem hk))

omit [DecidableEq ι] in
/-- Every affine expression in the cube coordinates has degree at most one. -/
theorem degreeLE_affine [Fintype ι] (coords : X → ι → F₂) (c : F₂) (a : ι → F₂) :
    (fun x => c + ∑ i, a i * coords x i) ∈ degreeLE coords 1 := by
  have hsum : (∑ i, a i • (fun x => coords x i)) ∈ degreeLE coords 1 :=
    (degreeLE coords 1).sum_mem fun i _ => (degreeLE coords 1).smul_mem _ (degreeLE_coord coords i)
  have heq : ((fun _ => c) + ∑ i, a i • (fun x => coords x i)) =
      (fun x => c + ∑ i, a i * coords x i) := by
    funext x
    simp [Finset.sum_apply, Pi.smul_def, smul_eq_mul]
  rw [← heq]
  exact (degreeLE coords 1).add_mem (degreeLE_const coords c 1) hsum

end Degree

section Determinant

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem det_eq_sum_involutions (A : Matrix J J F₂) (hA : ∀ i j, A i j = A j i) :
    A.det = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm J)).filter (fun σ => σ⁻¹ = σ),
      ∏ i, A (σ i) i := by
  classical
  let term (σ : Equiv.Perm J) : F₂ := ∏ i, A (σ i) i
  have hsign (σ : Equiv.Perm J) : ((Equiv.Perm.sign σ : ℤ) : F₂) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · rw [h]
      decide
  have hexpand : A.det = ∑ σ, term σ := by
    simp [Matrix.det_apply', hsign, term]
  have hinv (σ : Equiv.Perm J) : term σ⁻¹ = term σ := by
    change (∏ i, A (σ⁻¹ i) i) = ∏ i, A (σ i) i
    rw [← Equiv.prod_comp σ (fun i => A (σ⁻¹ i) i)]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact Finset.prod_congr rfl fun i _ => hA i (σ i)
  have hcancel : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm J)).filter (fun σ => ¬ σ⁻¹ = σ),
      term σ = 0 := by
    refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _
      rw [hinv, binary_add_self]
    · intro σ hσ _
      simpa using hσ
    · intro σ hσ
      have hne := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Ne.symm hne⟩
    · intro σ _
      exact inv_inv σ
  rw [hexpand, ← Finset.sum_filter_add_sum_filter_not (p := fun σ : Equiv.Perm J => σ⁻¹ = σ) (f := term),
    hcancel, add_zero]

variable [LinearOrder J]

omit [DecidableEq J] in
private theorem involution_term_eq_representatives
    (A : Matrix J J F₂) (hA : ∀ i j, A i j = A j i)
    (σ : Equiv.Perm J) (hσ : σ⁻¹ = σ) :
    (∏ i, A (σ i) i) =
      ∏ i ∈ (Finset.univ : Finset J).filter (fun i => i ≤ σ i), A (σ i) i := by
  have hσ₂ (i : J) : σ (σ i) = i := by
    have hh := σ.symm_apply_apply i
    change σ⁻¹ (σ i) = i at hh
    rwa [hσ] at hh
  suffices hz : (∏ i, A (σ i) i) = 0 ↔
      (∏ i ∈ (Finset.univ : Finset J).filter (fun i => i ≤ σ i), A (σ i) i) = 0 by
    rcases binary_cases (∏ i, A (σ i) i) with h | h
    · exact h.trans (hz.mp h).symm
    · rcases binary_cases (∏ i ∈ (Finset.univ : Finset J).filter (fun i => i ≤ σ i),
        A (σ i) i) with h' | h'
      · have := h.symm.trans (hz.mpr h')
        contradiction
      · exact h.trans h'.symm
  let f : J → F₂ := fun i => A (σ i) i
  change (∏ i, f i) = 0 ↔ (∏ i ∈ (Finset.univ : Finset J).filter (fun i => i ≤ σ i), f i) = 0
  rw [Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    rcases le_total i (σ i) with h | h
    · exact ⟨i, h, hi⟩
    · refine ⟨σ i, by rwa [hσ₂], ?_⟩
      change A (σ (σ i)) (σ i) = 0
      rwa [hσ₂, hA]
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩

private theorem representatives_card_lt (σ : Equiv.Perm J) (hσ : σ⁻¹ = σ) (hne : σ ≠ 1) :
    ((Finset.univ : Finset J).filter (fun i => i ≤ σ i)).card < Fintype.card J := by
  have hσ₂ (i : J) : σ (σ i) = i := by
    have hh := σ.symm_apply_apply i
    change σ⁻¹ (σ i) = i at hh
    rwa [hσ] at hh
  have hmove : ∃ i, σ i ≠ i := by
    by_contra! hh
    apply hne
    ext i
    exact hh i
  obtain ⟨i, hi⟩ := hmove
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have hall (j : J) : j ≤ σ j := by
    have hj : j ∈ (Finset.univ : Finset J).filter (fun k => k ≤ σ k) := by rw [h]; simp
    exact (Finset.mem_filter.mp hj).2
  have hback := hall (σ i)
  rw [hσ₂] at hback
  exact hi (le_antisymm hback (hall i))

end Determinant

section Pencil

variable {X ι : Type*} [LinearOrder ι]

/-- The determinant of a principal minor equals its squarefree diagonal monomial
up to terms of strictly lower degree. The coordinate functions may be restricted
to an arbitrary domain. -/
theorem principal_det_sub_monomial_mem_degreeLE
    (coords : X → ι → F₂) (M : X → Matrix ι ι F₂)
    (hsymm : ∀ x i j, M x i j = M x j i)
    (hdiag : ∀ x i, M x i i = coords x i)
    (haff : ∀ i j, (fun x => M x i j) ∈ degreeLE coords 1)
    (s : Finset ι) :
    (fun x => (M x).submatrix (fun i : s => i.1) (fun i : s => i.1) |>.det) -
        monomial coords s ∈ degreeLE coords (s.card - 1) := by
  classical
  let involutions := (Finset.univ : Finset (Equiv.Perm s)).filter (fun σ => σ⁻¹ = σ)
  let term (σ : Equiv.Perm s) : X → F₂ := fun x => ∏ i, M x (σ i).1 i.1
  have hid : (1 : Equiv.Perm s) ∈ involutions := by simp [involutions]
  have hidterm : term 1 = monomial coords s := by
    funext x
    simp only [term, Equiv.Perm.one_apply, hdiag, monomial]
    exact Finset.prod_coe_sort _ _
  have hsum : (fun x => ((M x).submatrix (fun i : s => i.1) (fun i : s => i.1)).det) =
      ∑ σ ∈ involutions, term σ := by
    funext x
    rw [Finset.sum_apply]
    exact det_eq_sum_involutions _ fun i j => hsymm x i.1 j.1
  rw [hsum, ← hidterm, ← Finset.sum_erase_add _ _ hid, add_sub_cancel_right]
  apply (degreeLE coords (s.card - 1)).sum_mem
  intro σ hσ
  have hinv := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hσ)).2
  have hne := Finset.ne_of_mem_erase hσ
  let reps := (Finset.univ : Finset s).filter (fun i => i ≤ σ i)
  have heq : term σ = ∏ i ∈ reps, (fun x => M x (σ i).1 i.1) := by
    funext x
    rw [Finset.prod_apply]
    exact involution_term_eq_representatives ((M x).submatrix Subtype.val Subtype.val)
      (fun i j => hsymm x i.1 j.1) σ hinv
  rw [heq]
  refine degreeLE_mono coords (Nat.le_sub_one_of_lt ?_) (degreeLE_prod coords reps _ fun i _ => haff _ _)
  simpa [reps] using representatives_card_lt σ hinv hne

end Pencil

section Footprint

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

private theorem point_indicator_mem_degreeLE [DecidableEq X] (coords : X → ι → F₂)
    (hinj : Function.Injective coords) (a : X) :
    Pi.single a (1 : F₂) ∈ degreeLE coords (Fintype.card ι) := by
  classical
  let factor (i : ι) : X → F₂ := fun x => (1 + coords a i) + coords x i
  have haff (i : ι) : factor i ∈ degreeLE coords 1 := by
    exact (degreeLE coords 1).add_mem (degreeLE_const coords _ 1) (degreeLE_coord coords i)
  have hprod : (∏ i, factor i) ∈ degreeLE coords (Fintype.card ι) := by
    simpa using degreeLE_prod coords Finset.univ factor (fun i _ => haff i)
  have heq : (∏ i, factor i) = Pi.single a (1 : F₂) := by
    funext x
    rw [Finset.prod_apply]
    by_cases hxa : x = a
    · subst x
      simp [factor, add_assoc, binary_add_self]
    · rw [Pi.single_eq_of_ne hxa]
      have hdiff : ∃ i, coords x i ≠ coords a i := by
        by_contra! h
        exact hxa (hinj (funext h))
      obtain ⟨i, hi⟩ := hdiff
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rcases binary_cases (coords a i) with ha | ha <;>
        rcases binary_cases (coords x i) with hx | hx <;> simp_all [factor, binary_add_self]
  rwa [heq] at hprod

theorem all_monomials_span (coords : X → ι → F₂) [Fintype X]
    (hinj : Function.Injective coords) :
    degreeLE coords (Fintype.card ι) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun F₂ X).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  rw [Pi.basisFun_apply]
  exact point_indicator_mem_degreeLE coords hinj a

private theorem card_monomial_index (r : ℕ) :
    Fintype.card {s : Finset ι // s.card ≤ r} =
      ∑ j ∈ Finset.range (r + 1), (Fintype.card ι).choose j := by
  classical
  let levels := (Finset.range (r + 1)).biUnion (fun j => (Finset.univ : Finset ι).powersetCard j)
  have hmem (s : Finset ι) : s.card ≤ r ↔ s ∈ levels := by
    simp only [levels, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨fun hs => ⟨s.card, Nat.lt_succ_of_le hs, rfl⟩,
      fun ⟨j, hj, h⟩ => h.symm ▸ Nat.le_of_lt_succ hj⟩
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hmem), Fintype.card_coe]
  unfold levels
  rw [Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun s hi hj => hij ?_
    exact (Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2

/-- If the monomials above degree `r` each reduce to lower-degree monomials on
a set of cube points, the number of points is bounded by the binomial sum. -/
theorem card_le_sum_choose_of_monomial_reduction [Fintype X]
    (coords : X → ι → F₂) (hinj : Function.Injective coords) (r : ℕ)
    (hreduce : ∀ s : Finset ι, r < s.card →
      monomial coords s ∈ degreeLE coords (s.card - 1)) :
    Fintype.card X ≤ ∑ j ∈ Finset.range (r + 1), (Fintype.card ι).choose j := by
  classical
  have hlow (d : ℕ) : ∀ s : Finset ι, s.card = d → monomial coords s ∈ degreeLE coords r := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro s hs
      by_cases hsr : s.card ≤ r
      · exact monomial_mem_degreeLE coords hsr
      · have hlt : r < s.card := Nat.lt_of_not_ge hsr
        have hspan : degreeLE coords (s.card - 1) ≤ degreeLE coords r := by
          apply Submodule.span_le.mpr
          rintro _ ⟨⟨t, ht⟩, rfl⟩
          exact ih t.card (by omega) t rfl
        exact hspan (hreduce s hlt)
  have htop : degreeLE coords r = ⊤ := by
    apply top_unique
    rw [← all_monomials_span coords hinj]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, _⟩, rfl⟩
    exact hlow _ s rfl
  rw [← card_monomial_index (ι := ι) r, ← Module.finrank_fintype_fun_eq_card F₂]
  exact finrank_le_of_span_eq_top htop

end Footprint

section Rank

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The lower tail of the rank of a symmetric affine binary pencil with
coordinate diagonal is at most the corresponding binomial lower tail. -/
theorem card_rank_le_sum_choose
    (M : (ι → F₂) → Matrix ι ι F₂)
    (hsymm : ∀ t i j, M t i j = M t j i)
    (hdiag : ∀ t i, M t i i = t i)
    (haff : ∀ i j, ∃ b : F₂, ∃ a : ι → F₂, ∀ t, M t i j = b + ∑ k, a k * t k)
    (r : ℕ) :
    Fintype.card {t : ι → F₂ // (M t).rank ≤ r} ≤
      ∑ j ∈ Finset.range (r + 1), (Fintype.card ι).choose j := by
  classical
  let L := {t : ι → F₂ // (M t).rank ≤ r}
  let coords : L → ι → F₂ := Subtype.val
  apply card_le_sum_choose_of_monomial_reduction coords Subtype.val_injective r
  intro s hs
  have hdeg (i j : ι) : (fun t : L => M t.1 i j) ∈ degreeLE coords 1 := by
    obtain ⟨b, a, ha⟩ := haff i j
    have heq : (fun t : L => M t.1 i j) = fun t => b + ∑ k, a k * coords t k :=
      funext fun t => ha t.1
    rw [heq]
    exact degreeLE_affine coords b a
  have hminor := principal_det_sub_monomial_mem_degreeLE coords (fun t => M t.1)
    (fun t => hsymm t.1) (fun t => hdiag t.1) hdeg s
  have hzero : (fun t : L => ((M t.1).submatrix (fun i : s => i.1) (fun i : s => i.1)).det) = 0 := by
    funext t
    let A := (M t.1).submatrix (fun i : s => i.1) (fun i : s => i.1)
    change A.det = 0
    by_contra h
    have hd : A.det = 1 := (binary_cases A.det).resolve_left h
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (hd.symm ▸ isUnit_one)
    have hcard := Matrix.rank_of_isUnit A hu
    have hle := Matrix.rank_submatrix_le (M t.1) (fun i : s => i.1) (fun i : s => i.1)
    have hr : s.card ≤ r := by simpa [A, hcard] using hle.trans t.2
    omega
  rw [hzero, zero_sub] at hminor
  exact (degreeLE coords (s.card - 1)).neg_mem_iff.mp hminor

private def binarySupport (t : ι → F₂) : Finset ι :=
  Finset.univ.filter (fun i => t i ≠ 0)

private theorem rank_diagonal_eq_card_binarySupport (t : ι → F₂) :
    (Matrix.diagonal t).rank = (binarySupport t).card := by
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  rfl

/-- The pencil of diagonal matrices attains equality in every rank tail. -/
theorem card_diagonal_rank_le_eq_sum_choose (r : ℕ) :
    Fintype.card {t : ι → F₂ // (Matrix.diagonal t).rank ≤ r} =
      ∑ j ∈ Finset.range (r + 1), (Fintype.card ι).choose j := by
  classical
  rw [← card_monomial_index (ι := ι) r]
  refine Fintype.card_congr
    { toFun := fun t => ⟨binarySupport t.1, rank_diagonal_eq_card_binarySupport t.1 ▸ t.2⟩
      invFun := fun s => ⟨fun i => if i ∈ s.1 then 1 else 0, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [rank_diagonal_eq_card_binarySupport]
    have heq : binarySupport (fun i => if i ∈ s.1 then 1 else 0) = s.1 := by
      ext i
      by_cases hi : i ∈ s.1 <;> simp [binarySupport, hi]
    rw [heq]
    exact s.2
  · intro t
    apply Subtype.ext
    funext i
    rcases binary_cases (t.1 i) with hi | hi <;> simp [binarySupport, hi]
  · intro s
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ s.1 <;> simp [binarySupport, hi]

end Rank

section Moment

private theorem pow_eq_sum_rank_tails (lam : ℝ) {k m : ℕ} (hkm : k ≤ m) :
    lam ^ k = lam ^ m +
      ∑ r ∈ Finset.range m, if k ≤ r then lam ^ r - lam ^ (r + 1) else 0 := by
  induction m with
  | zero => simp [Nat.eq_zero_of_le_zero hkm]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases h : k ≤ m
    · rw [if_pos h]
      linarith only [ih h]
    · have hk : k = m + 1 := by omega
      rw [if_neg h, add_zero]
      have hz : (∑ r ∈ Finset.range m, if k ≤ r then lam ^ r - lam ^ (r + 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hrs := Finset.mem_range.mp hr
        rw [if_neg (by omega)]
      rw [hz, add_zero, hk]

private theorem sum_pow_eq_sum_rank_tails {T : Type*} [Fintype T] (f : T → ℕ) (m : ℕ)
    (hf : ∀ t, f t ≤ m) (lam : ℝ) :
    (∑ t, lam ^ f t) = (Fintype.card T : ℝ) * lam ^ m +
      ∑ r ∈ Finset.range m, (Fintype.card {t : T // f t ≤ r} : ℝ) *
        (lam ^ r - lam ^ (r + 1)) := by
  classical
  have hexpand (t : T) := pow_eq_sum_rank_tails lam (hf t)
  simp_rw [hexpand, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro r _
    rw [Fintype.card_subtype, ← Finset.sum_filter]
    simp [mul_sub]

private theorem sum_pow_le_of_rank_tails_le {T : Type*} [Fintype T] (f g : T → ℕ) (m : ℕ)
    (hf : ∀ t, f t ≤ m) (hg : ∀ t, g t ≤ m)
    (htail : ∀ r, Fintype.card {t : T // f t ≤ r} ≤ Fintype.card {t : T // g t ≤ r})
    (lam : ℝ) (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1) :
    (∑ t, lam ^ f t) ≤ ∑ t, lam ^ g t := by
  rw [sum_pow_eq_sum_rank_tails f m hf lam, sum_pow_eq_sum_rank_tails g m hg lam]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast htail r)
  rw [sub_nonneg, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h₀ _) h₁

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private theorem sum_pow_diagonal_rank (lam : ℝ) :
    (∑ t : ι → F₂, lam ^ (Matrix.diagonal t).rank) = (1 + lam) ^ Fintype.card ι := by
  classical
  have hweight (t : ι → F₂) : lam ^ (Matrix.diagonal t).rank =
      ∏ i : ι, if t i = 0 then (1 : ℝ) else lam := by
    rw [rank_diagonal_eq_card_binarySupport, binarySupport, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : t i = 0 <;> simp [hi]
  have hbit : (∑ a : F₂, if a = 0 then (1 : ℝ) else lam) = 1 + lam := by
    let f : F₂ → ℝ := fun a => if a = 0 then 1 else lam
    have heq : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f
    simpa [f] using heq
  simp_rw [hweight]
  rw [← Fintype.prod_sum (fun _ : ι => fun a : F₂ => if a = 0 then (1 : ℝ) else lam)]
  simp [hbit]

/-- The uniform rank moment is bounded by the moment of the binomial law. -/
theorem average_pow_rank_le
    (M : (ι → F₂) → Matrix ι ι F₂)
    (hsymm : ∀ t i j, M t i j = M t j i)
    (hdiag : ∀ t i, M t i i = t i)
    (haff : ∀ i j, ∃ b : F₂, ∃ a : ι → F₂, ∀ t, M t i j = b + ∑ k, a k * t k)
    (lam : ℝ) (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1) :
    (∑ t, lam ^ (M t).rank) / (2 : ℝ) ^ Fintype.card ι ≤
      ((1 + lam) / 2) ^ Fintype.card ι := by
  have htail (r : ℕ) : Fintype.card {t : ι → F₂ // (M t).rank ≤ r} ≤
      Fintype.card {t : ι → F₂ // (Matrix.diagonal t).rank ≤ r} := by
    rw [card_diagonal_rank_le_eq_sum_choose]
    exact card_rank_le_sum_choose M hsymm hdiag haff r
  have hsum := sum_pow_le_of_rank_tails_le (fun t => (M t).rank)
    (fun t => (Matrix.diagonal t).rank) (Fintype.card ι)
    (fun t => Matrix.rank_le_card_width (M t))
    (fun t => Matrix.rank_le_card_width (Matrix.diagonal t)) htail lam h₀ h₁
  rw [div_pow, ← sum_pow_diagonal_rank]
  exact div_le_div_of_nonneg_right hsum (pow_nonneg (by positivity) _)

end Moment

end SumDifference.GHZQuadraticPencil
