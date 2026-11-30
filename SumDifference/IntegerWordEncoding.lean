/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EmpiricalWords
import SumDifference.WordFibers

/-! An integer polynomial evaluation embeds each finite word orbit in ℤ²
while preserving every selected rational-row image and its uniform fibers.
The base is constructed by finite polynomial-root avoidance. -/

noncomputable section
open scoped BigOperators Classical
namespace SumDifference.Homogenization

def wordPolynomial {N : ℕ} (v : Fin N → ℚ) : Polynomial ℚ :=
  ∑ i : Fin N, Polynomial.monomial i.val (v i)

theorem wordPolynomial_coeff {N : ℕ} (v : Fin N → ℚ) (j : Fin N) :
    (wordPolynomial v).coeff j.val = v j := by
  rw [wordPolynomial,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have hv : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [hv]
  · simp

theorem wordPolynomial_injective (N : ℕ) : Function.Injective (wordPolynomial (N := N)) := by
  intro v w he
  funext i
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff i.val) he
  simpa only [wordPolynomial_coeff] using hc

def rationalWordEncode {N : ℕ} (B : ℤ) (v : Fin N → ℚ) : ℚ :=
  ∑ i : Fin N, (B : ℚ)^i.val*v i

theorem wordPolynomial_eval {N : ℕ} (B : ℤ) (v : Fin N → ℚ) :
    (wordPolynomial v).eval (B : ℚ) = rationalWordEncode B v := by
  simp only [wordPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial,rationalWordEncode,mul_comm]

/-- A nonzero rational polynomial has a nonroot among integer arguments. -/
theorem exists_integer_eval_ne_zero (P : Polynomial ℚ) (hP : P ≠ 0) :
    ∃ B : ℤ, P.eval (B : ℚ) ≠ 0 := by
  have hf : {B : ℤ | P.IsRoot (B : ℚ)}.Finite :=
    Set.Finite.preimage (f := fun B : ℤ => (B : ℚ)) Int.cast_injective.injOn
      (Polynomial.finite_setOf_isRoot hP)
  obtain ⟨B,hB⟩ := hf.exists_notMem
  exact ⟨B,hB⟩

/-- One integer base encodes an arbitrary finite collection of rational words
injectively. This is proved by avoiding roots of the product of differences. -/
theorem exists_integer_word_encoding (N : ℕ) (A : Finset (Fin N → ℚ)) :
    ∃ B : ℤ, Set.InjOn (rationalWordEncode B) (A : Set (Fin N → ℚ)) := by
  let P : Polynomial ℚ := ∏ u ∈ A, ∏ v ∈ A,
    if u = v then 1 else wordPolynomial u-wordPolynomial v
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    split_ifs with he
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (fun hp => he (wordPolynomial_injective N hp))
  obtain ⟨B,hB⟩ := exists_integer_eval_ne_zero P hP
  refine ⟨B,?_⟩
  intro u hu v hv he
  by_contra huv
  let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (B : ℚ)
  have hp : ev P ≠ 0 := hB
  simp only [P,map_prod] at hp
  have hpv := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hp u hu) v hv
  rw [if_neg huv,map_sub] at hpv
  change (wordPolynomial u).eval (B : ℚ)-(wordPolynomial v).eval (B : ℚ) ≠ 0 at hpv
  rw [wordPolynomial_eval,wordPolynomial_eval,he,sub_self] at hpv
  exact hpv rfl


def integerWordEncode {N : ℕ} (B : ℤ) (v : Fin N → ℤ) : ℤ :=
  ∑ i : Fin N, B^i.val*v i

theorem rationalWordEncode_cast {N : ℕ} (B : ℤ) (v : Fin N → ℤ) :
    rationalWordEncode B (fun i => (v i : ℚ)) = (integerWordEncode B v : ℚ) := by
  simp only [rationalWordEncode,integerWordEncode,Int.cast_sum,Int.cast_mul,Int.cast_pow]

def integerPairEncode {N : ℕ} (B : ℤ) (w : Fin N → ℤ × ℤ) : ℤ × ℤ :=
  (integerWordEncode B (fun i => (w i).1),integerWordEncode B (fun i => (w i).2))

def rationalRow (r : ℚ × ℚ) (z : ℤ × ℤ) : ℚ := r.1*(z.1 : ℚ)+r.2*(z.2 : ℚ)

theorem rationalRow_encode {N : ℕ} (B : ℤ) (r : ℚ × ℚ) (w : Fin N → ℤ × ℤ) :
    rationalRow r (integerPairEncode B w) = rationalWordEncode B (rationalRow r ∘ w) := by
  simp only [rationalRow,integerPairEncode,integerWordEncode,rationalWordEncode,
    Int.cast_sum,Int.cast_mul,Int.cast_pow,Function.comp_apply,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A finite row family, enlarged by both coordinate projections. -/
def encodingRows (R : Finset (ℚ × ℚ)) : Finset (ℚ × ℚ) := R ∪ {(1,0),(0,1)}

def rowWordFamily {N : ℕ} (R : Finset (ℚ × ℚ)) (w : Fin N → ℤ × ℤ) :
    Finset (Fin N → ℚ) :=
  (encodingRows R).biUnion (fun r => wordOrbit N (rationalRow r ∘ w))

theorem rowWordFamily_mem {N : ℕ} (R : Finset (ℚ × ℚ)) (w : Fin N → ℤ × ℤ)
    (r : ℚ × ℚ) (hr : r ∈ encodingRows R) (v : Fin N → ℤ × ℤ)
    (hv : v ∈ wordOrbit N w) : rationalRow r ∘ v ∈ rowWordFamily R w := by
  apply Finset.mem_biUnion.mpr
  refine ⟨r,hr,?_⟩
  simp only [wordOrbit,Set.Finite.mem_toFinset,MulAction.mem_orbit_iff] at hv ⊢
  obtain ⟨g,rfl⟩ := hv
  exact ⟨g,rfl⟩

theorem integerPairEncode_injOn {N : ℕ} (R : Finset (ℚ × ℚ))
    (w : Fin N → ℤ × ℤ) (B : ℤ)
    (hB : Set.InjOn (rationalWordEncode B) (rowWordFamily R w : Set (Fin N → ℚ))) :
    Set.InjOn (integerPairEncode B) (wordOrbit N w : Set (Fin N → ℤ × ℤ)) := by
  intro v hv u hu he
  have hx : rationalRow (1,0) ∘ v = rationalRow (1,0) ∘ u := by
    apply hB (rowWordFamily_mem R w (1,0) (by simp [encodingRows]) v hv)
      (rowWordFamily_mem R w (1,0) (by simp [encodingRows]) u hu)
    rw [← rationalRow_encode,← rationalRow_encode,he]
  have hy : rationalRow (0,1) ∘ v = rationalRow (0,1) ∘ u := by
    apply hB (rowWordFamily_mem R w (0,1) (by simp [encodingRows]) v hv)
      (rowWordFamily_mem R w (0,1) (by simp [encodingRows]) u hu)
    rw [← rationalRow_encode,← rationalRow_encode,he]
  funext i
  apply Prod.ext
  · apply Int.cast_injective (α := ℚ)
    simpa only [Function.comp_apply,rationalRow,one_mul,zero_mul,add_zero] using congrFun hx i
  · apply Int.cast_injective (α := ℚ)
    simpa only [Function.comp_apply,rationalRow,one_mul,zero_mul,zero_add] using congrFun hy i

/-- The integer pair set obtained from a permutation orbit. -/
def encodedWordSet {N : ℕ} (B : ℤ) (w : Fin N → ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (wordOrbit N w).image (integerPairEncode B)

theorem encodedWordSet_card {N : ℕ} (R : Finset (ℚ × ℚ))
    (w : Fin N → ℤ × ℤ) (B : ℤ)
    (hB : Set.InjOn (rationalWordEncode B) (rowWordFamily R w : Set (Fin N → ℚ))) :
    (encodedWordSet B w).card = (wordOrbit N w).card :=
  Finset.card_image_of_injOn (integerPairEncode_injOn R w B hB)

theorem encodedWordSet_row_image {N : ℕ} (B : ℤ) (w : Fin N → ℤ × ℤ)
    (r : ℚ × ℚ) :
    (encodedWordSet B w).image (rationalRow r) =
      (wordOrbit N (rationalRow r ∘ w)).image (rationalWordEncode B) := by
  ext y
  simp only [encodedWordSet,Finset.mem_image]
  constructor
  · rintro ⟨z,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨rationalRow r ∘ v,?_,(rationalRow_encode B r v).symm⟩
    simp only [wordOrbit,Set.Finite.mem_toFinset,MulAction.mem_orbit_iff] at hv ⊢
    obtain ⟨g,rfl⟩ := hv
    exact ⟨g,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    simp only [wordOrbit,Set.Finite.mem_toFinset,MulAction.mem_orbit_iff] at hv
    obtain ⟨g,rfl⟩ := hv
    refine ⟨integerPairEncode B (g • w),⟨g • w,?_,rfl⟩,?_⟩
    · simp only [wordOrbit,Set.Finite.mem_toFinset,MulAction.mem_orbit_iff]
      exact ⟨g,rfl⟩
    · exact rationalRow_encode B r (g • w)

theorem encodedWordSet_row_card {N : ℕ} (R : Finset (ℚ × ℚ))
    (w : Fin N → ℤ × ℤ) (B : ℤ)
    (hB : Set.InjOn (rationalWordEncode B) (rowWordFamily R w : Set (Fin N → ℚ)))
    (r : ℚ × ℚ) (hr : r ∈ encodingRows R) :
    ((encodedWordSet B w).image (rationalRow r)).card =
      (wordOrbit N (rationalRow r ∘ w)).card := by
  rw [encodedWordSet_row_image]
  apply Finset.card_image_of_injOn
  exact hB.mono (by intro v hv; exact Finset.mem_biUnion.mpr ⟨r,hr,hv⟩)

/-- Simultaneous exact joint and row-image cardinalities for a finite family.
The construction is a subset of ℤ². -/
theorem exists_encodedWordSet {N : ℕ} (R : Finset (ℚ × ℚ)) (w : Fin N → ℤ × ℤ) :
    ∃ G : Finset (ℤ × ℤ), G.card = (wordOrbit N w).card ∧
      ∀ r ∈ encodingRows R,
        (G.image (rationalRow r)).card = (wordOrbit N (rationalRow r ∘ w)).card := by
  obtain ⟨B,hB⟩ := exists_integer_word_encoding N (rowWordFamily R w)
  exact ⟨encodedWordSet B w,encodedWordSet_card R w B hB,
    fun r hr => encodedWordSet_row_card R w B hB r hr⟩


theorem encodedWordSet_row_fiber_card {N : ℕ} (R : Finset (ℚ × ℚ))
    (w : Fin N → ℤ × ℤ) (B : ℤ)
    (hB : Set.InjOn (rationalWordEncode B) (rowWordFamily R w : Set (Fin N → ℚ)))
    (r : ℚ × ℚ) (hr : r ∈ encodingRows R)
    (y : Fin N → ℚ) (hy : y ∈ wordOrbit N (rationalRow r ∘ w)) :
    ((encodedWordSet B w).filter (fun z => rationalRow r z = rationalWordEncode B y)).card =
      ((wordOrbit N w).filter (fun v => rationalRow r ∘ v = y)).card := by
  have hf : (wordOrbit N w).filter
      (fun v => rationalRow r (integerPairEncode B v) = rationalWordEncode B y) =
      (wordOrbit N w).filter (fun v => rationalRow r ∘ v = y) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv,he⟩
      refine ⟨hv,?_⟩
      apply hB (rowWordFamily_mem R w r hr v hv)
        (Finset.mem_biUnion.mpr ⟨r,hr,hy⟩)
      rw [← rationalRow_encode]
      exact he
    · rintro ⟨hv,he⟩
      exact ⟨hv,by rw [rationalRow_encode,he]⟩
  rw [encodedWordSet,Finset.filter_image,hf]
  apply Finset.card_image_of_injOn
  exact (integerPairEncode_injOn R w B hB).mono (Finset.filter_subset _ _)

/-- Every retained rational row has equal nonempty fibers in the encoded set. -/
theorem exists_encodedWordSet_uniform {N : ℕ} (R : Finset (ℚ × ℚ)) (w : Fin N → ℤ × ℤ) :
    ∃ G : Finset (ℤ × ℤ), G.Nonempty ∧ G.card = (wordOrbit N w).card ∧
      ∀ r ∈ encodingRows R,
        (G.image (rationalRow r)).card = (wordOrbit N (rationalRow r ∘ w)).card ∧
        ∀ b ∈ G.image (rationalRow r),
          (G.filter (fun z => rationalRow r z = b)).card =
            ((wordOrbit N w).filter (fun v => rationalRow r ∘ v = rationalRow r ∘ w)).card := by
  obtain ⟨B,hB⟩ := exists_integer_word_encoding N (rowWordFamily R w)
  refine ⟨encodedWordSet B w,?_,encodedWordSet_card R w B hB,?_⟩
  · exact Finset.image_nonempty.mpr ⟨w,wordOrbit_self_mem N w⟩
  · intro r hr
    refine ⟨encodedWordSet_row_card R w B hB r hr,?_⟩
    intro b hb
    rw [encodedWordSet_row_image] at hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    rw [encodedWordSet_row_fiber_card R w B hB r hr y hy]
    convert wordOrbit_filter_card_uniform N w (rationalRow r) y hy using 1 <;> congr 1 <;> ext v <;> simp only [Finset.mem_filter]

end SumDifference.Homogenization
