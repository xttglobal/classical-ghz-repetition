/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZQuadraticResponse
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.Order.DenselyOrdered

/-! Fourier bounds using all degree-two scalar combinations of a GHZ response. -/

noncomputable section
open Finset Matrix
open scoped Topology

namespace SumDifference.GHZQuadraticFilter

open EndpointGHZ GHZAffineCover GHZQuadraticResponse GHZQuadraticPencil

private abbrev BitMatrix (n : ℕ) := Matrix (Fin n) (Fin n) F₂

private theorem bit_add_self (a : F₂) : a + a = 0 := by
  rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]

private theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, Fintype.card_pi, ZMod.card]

private theorem exists_coordinate_equiv {n : ℕ} (D : Submodule F₂ (Bits n)) :
    ∃ (p : Fin (Module.finrank F₂ D) → Fin n)
      (e : D ≃ₗ[F₂] Bits (Module.finrank F₂ D)),
      Function.Injective p ∧ ∀ s i, e s i = (s : Bits n) (p i) := by
  classical
  let b := Pi.basisFun F₂ (Fin n)
  let f : Fin n → Module.Dual F₂ D := D.dualRestrict ∘ b.dualBasis
  have hspan : Submodule.span F₂ (Set.range f) = ⊤ := by
    rw [show Set.range f = D.dualRestrict '' Set.range b.dualBasis by rw [Set.range_comp],
      ← Submodule.map_span, b.dualBasis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr (Subspace.dualRestrict_surjective (W := D))]
  let I := (linearIndepOn_empty F₂ (id : Module.Dual F₂ D → _)).extend
    (Set.empty_subset (Set.range f))
  let B : Module.Basis I F₂ (Module.Dual F₂ D) := Module.Basis.ofSpan hspan.ge
  letI : Finite (Module.Dual F₂ D) :=
    Finite.of_injective (fun l : Module.Dual F₂ D => (l : D → F₂)) LinearMap.coe_injective
  letI : Finite I := Finite.of_injective B B.injective
  letI : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = Module.finrank F₂ D := by
    rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]
  let B' := B.reindex (Fintype.equivFinOfCardEq hcard)
  have hmem (i : Fin (Module.finrank F₂ D)) : ∃ j, f j = B' i := by
    have hsub : Set.range B ⊆ Set.range f := Module.Basis.ofSpan_subset hspan.ge
    exact hsub ⟨(Fintype.equivFinOfCardEq hcard).symm i, by simp [B']⟩
  choose p hp using hmem
  refine ⟨p, (Module.evalEquiv F₂ D).trans B'.dualBasis.equivFun, ?_, ?_⟩
  · intro i j hij
    exact B'.injective ((hp i).symm.trans ((congrArg f hij).trans (hp j)))
  · intro s i
    simp [LinearEquiv.trans_apply, Module.Basis.dualBasis_equivFun, ← hp i, f, b,
      Pi.basisFun_repr]

/-- The squarefree monomials form the Boolean polynomial basis of scalar responses. -/
def monomialBasis (n : ℕ) : Module.Basis (Finset (Fin n)) F₂ (Bits n → F₂) := by
  classical
  apply basisOfTopLeSpanOfCardEqFinrank (monomial (id : Bits n → _))
  · have hspan := all_monomials_span (id : Bits n → _) Function.injective_id
    rw [degreeLE] at hspan
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨a.1, rfl⟩
  · rw [Fintype.card_finset, Fintype.card_fin, Module.finrank_pi, card_bits]

@[simp] theorem monomialBasis_apply {n : ℕ} (s : Finset (Fin n)) :
    monomialBasis n s = monomial (id : Bits n → _) s := by
  classical
  exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) s

private theorem scalar_degree_iff {n d : ℕ} (q : Bits n → F₂) :
    q ∈ degreeLE (id : Bits n → _) d ↔
      ∀ s : Finset (Fin n), d < s.card → (monomialBasis n).repr q s = 0 := by
  classical
  constructor
  · intro hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨⟨t, ht⟩, rfl⟩ := hq
      intro s hs
      have hts : t ≠ s := by intro h; subst t; omega
      change (monomialBasis n).repr (monomial (id : Bits n → _) t) s = 0
      rw [← monomialBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hts.symm]
    | zero => simp
    | add p q _ _ hp hq => intro s hs; simp [hp s hs, hq s hs]
    | smul a p _ hp => intro s hs; simp [hp s hs]
  · intro hq
    rw [← (monomialBasis n).sum_repr q]
    apply (degreeLE (id : Bits n → _) d).sum_mem
    intro s _
    by_cases hs : s.card ≤ d
    · rw [monomialBasis_apply]
      exact (degreeLE (id : Bits n → _) d).smul_mem _ (monomial_mem_degreeLE _ hs)
    · simp [hq s (by omega)]

/-- The vector coefficient of a squarefree monomial in a response. -/
def responseCoefficient {n : ℕ} (h : Bits n → Bits n) (s : Finset (Fin n)) : Bits n :=
  fun k => (monomialBasis n).repr (fun x => h x k) s

private def scalarCombination {n : ℕ} (h : Bits n → Bits n) : Bits n →ₗ[F₂] (Bits n → F₂) :=
  LinearMap.pi fun x => (dotProductBilin F₂ F₂).flip (h x)

private theorem scalarCombination_apply {n : ℕ} (h : Bits n → Bits n) (s x : Bits n) :
    scalarCombination h s x = s ⬝ᵥ h x := rfl

/-- Scalar combinations of a response with Boolean degree at most two. -/
def degreeFilter {n : ℕ} (h : Bits n → Bits n) : Submodule F₂ (Bits n) :=
  (degreeLE (id : Bits n → _) 2).comap (scalarCombination h)

/-- The span of response coefficient vectors of degree at least three. -/
def highCoefficientSpan {n : ℕ} (h : Bits n → Bits n) : Submodule F₂ (Bits n) :=
  Submodule.span F₂ (Set.range fun s : {s : Finset (Fin n) // 2 < s.card} => responseCoefficient h s)

private theorem scalar_repr {n : ℕ} (h : Bits n → Bits n) (s : Bits n) (u : Finset (Fin n)) :
    (monomialBasis n).repr (scalarCombination h s) u = s ⬝ᵥ responseCoefficient h u := by
  have heq : scalarCombination h s = ∑ k, s k • (fun x => h x k) := by
    funext x
    simp only [scalarCombination_apply, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  simp [responseCoefficient, dotProduct, smul_eq_mul]

/-- The scalar degree filter is the dot-product orthogonal complement of the
span of response coefficient vectors of degree at least three. -/
theorem degreeFilter_eq_orthogonal {n : ℕ} (h : Bits n → Bits n) :
    degreeFilter h = LinearMap.BilinForm.orthogonal (dotProductBilin F₂ F₂)
      (highCoefficientSpan h) := by
  ext s
  rw [show s ∈ degreeFilter h ↔ scalarCombination h s ∈ degreeLE (id : Bits n → _) 2 from Iff.rfl,
    scalar_degree_iff]
  simp_rw [scalar_repr]
  change (∀ u : Finset (Fin n), 2 < u.card → s ⬝ᵥ responseCoefficient h u = 0) ↔
    ∀ w ∈ highCoefficientSpan h, w ⬝ᵥ s = 0
  constructor
  · intro hs
    let L : Bits n →ₗ[F₂] F₂ := (dotProductBilin F₂ F₂).flip s
    have hle : highCoefficientSpan h ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      change responseCoefficient h u ⬝ᵥ s = 0
      exact (dotProduct_comm _ _).trans (hs u hu)
    exact fun w hw => LinearMap.mem_ker.mp (hle hw)
  · intro hs u hu
    rw [dotProduct_comm]
    exact hs _ (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)

private theorem dotProduct_nondegenerate (n : ℕ) :
    (dotProductBilin F₂ F₂ : LinearMap.BilinForm F₂ (Bits n)).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have h := hx (Pi.single i (1 : F₂))
    change x ⬝ᵥ (Pi.single i (1 : F₂)) = 0 at h
    simpa only [dotProduct_single_one, Pi.zero_apply] using h
  · intro x hx
    funext i
    have h := hx (Pi.single i (1 : F₂))
    change (Pi.single i (1 : F₂)) ⬝ᵥ x = 0 at h
    simpa only [single_one_dotProduct, Pi.zero_apply] using h

/-- The dimension of the scalar degree filter is the codimension of the high-degree span. -/
theorem finrank_degreeFilter {n : ℕ} (h : Bits n → Bits n) :
    Module.finrank F₂ (degreeFilter h) = n - Module.finrank F₂ (highCoefficientSpan h) := by
  rw [degreeFilter_eq_orthogonal, LinearMap.BilinForm.finrank_orthogonal (dotProduct_nondegenerate n),
    Module.finrank_pi, Fintype.card_fin]

private theorem scalar_degree_two_form {n : ℕ} {q : Bits n → F₂}
    (hq : q ∈ degreeLE (id : Bits n → _) 2) :
    ∃ (c : F₂) (a : Bits n) (Q : BitMatrix n), ∀ x, q x = c + a ⬝ᵥ x + x ⬝ᵥ (Q *ᵥ x) := by
  classical
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨⟨u, hu⟩, rfl⟩ := hq
    change ∃ (c : F₂) (a : Bits n) (Q : BitMatrix n),
      ∀ x, monomial id u x = c + a ⬝ᵥ x + x ⬝ᵥ (Q *ᵥ x)
    have hcard : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 := by omega
    rcases hcard with h | h | h
    · rw [Finset.card_eq_zero.mp h]
      exact ⟨1, 0, 0, fun x => by simp [monomial]⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      exact ⟨0, Pi.single i 1, 0, fun x => by simp [monomial]⟩
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
      refine ⟨0, 0, Matrix.single i j 1, fun x => ?_⟩
      simp [monomial, hij, Matrix.single_mulVec_eq, dotProduct_smul, mul_comm]
  | zero => exact ⟨0, 0, 0, fun x => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨c, a, P, hp⟩ := hp
    obtain ⟨d, b, Q, hq⟩ := hq
    refine ⟨c + d, a + b, P + Q, fun x => ?_⟩
    simp only [Pi.add_apply, hp, hq, add_dotProduct, add_mulVec, dotProduct_add]
    abel
  | smul r p _ hp =>
    obtain ⟨c, a, P, hp⟩ := hp
    refine ⟨r * c, r • a, r • P, fun x => ?_⟩
    simp [hp, smul_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_add]


private theorem linear_dot {n : ℕ} (L : Bits n →ₗ[F₂] F₂) (x : Bits n) :
    L x = x ⬝ᵥ (fun i => L (Pi.single i 1)) := by
  let b := Pi.basisFun F₂ (Fin n)
  calc
    L x = L (∑ i, b.repr x i • b i) := congrArg L (b.sum_repr x).symm
    _ = _ := by simp [b, Pi.basisFun_apply, Pi.basisFun_repr, dotProduct, smul_eq_mul]

private def basisBit {n : ℕ} (i : Fin n) : Bits n := Pi.single i 1

private def polarAt {n : ℕ} (h : Bits n → Bits n) (i j : Fin n) : Bits n :=
  h (basisBit i + basisBit j) + h (basisBit i) + h (basisBit j) + h 0

private def scalarPencil {n : ℕ} (h : Bits n → Bits n) (s : Bits n) : BitMatrix n :=
  Matrix.diagonal s + Matrix.of (fun i j => s ⬝ᵥ polarAt h i j)

private theorem scalarPencil_diag {n : ℕ} (h : Bits n → Bits n) (s : Bits n) (i : Fin n) :
    scalarPencil h s i i = s i := by
  have hz : polarAt h i i = 0 := by
    rw [polarAt, (cube_cancel (basisBit i) (basisBit i)).mpr rfl]
    funext k
    change h 0 k + h (basisBit i) k + h (basisBit i) k + h 0 k = 0
    linear_combination bit_add_self (h 0 k) + bit_add_self (h (basisBit i) k)
  simp [scalarPencil, hz]

private theorem scalarPencil_symm {n : ℕ} (h : Bits n → Bits n) (s : Bits n) (i j : Fin n) :
    scalarPencil h s i j = scalarPencil h s j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · have hpolar : polarAt h i j = polarAt h j i := by
      simp only [polarAt, add_comm (basisBit i) (basisBit j)]
      abel
    simp [scalarPencil, hij, Ne.symm hij, hpolar]

private theorem compressedPencil_affine {n m : ℕ} (h : Bits n → Bits n)
    (D : Submodule F₂ (Bits n)) (e : D ≃ₗ[F₂] Bits m) (p : Fin m → Fin n)
    (hp : Function.Injective p) (he : ∀ s i, e s i = (s : Bits n) (p i)) (i j : Fin m) :
    ∃ b : F₂, ∃ a : Bits m, ∀ z,
      (scalarPencil h (e.symm z)).submatrix p p i j = b + ∑ k, a k * z k := by
  classical
  by_cases hij : i = j
  · subst j
    refine ⟨0, fun k => if k = i then 1 else 0, ?_⟩
    intro z
    have hz := he (e.symm z) i
    rw [LinearEquiv.apply_symm_apply] at hz
    simp [scalarPencil_diag, ← hz, ite_mul]
  · let L : Bits m →ₗ[F₂] F₂ := ((dotProductBilin F₂ F₂).flip (polarAt h (p i) (p j))).comp
      (D.subtype.comp e.symm.toLinearMap)
    refine ⟨0, fun k => L (basisBit k), fun z => ?_⟩
    have hz := linear_dot L z
    change ((e.symm z : D) : Bits n) ⬝ᵥ polarAt h (p i) (p j) =
      z ⬝ᵥ (fun k => L (basisBit k)) at hz
    have hpne : p i ≠ p j := fun hj => hij (hp hj)
    simpa [scalarPencil, Matrix.diagonal_apply, hpne, dotProduct, mul_comm] using hz

private theorem scalar_quadratic_phase {n : ℕ} (t : Strategy n)
    (s : degreeFilter t.h) (x y : Bits n) :
    phase ((s : Bits n) * discrepancy t x y) =
      phase ((s : Bits n) * (t.f x + t.h x + t.h 0)) * phase ((s : Bits n) * (t.g y + t.h y)) *
        phase (x * (scalarPencil t.h s *ᵥ y)) := by
  obtain ⟨c, a, Q, hq⟩ := scalar_degree_two_form s.2
  simp only [scalarCombination_apply] at hq
  have hzero : (s : Bits n) ⬝ᵥ t.h 0 = c := by simp [hq]
  have hsep (u v : Bits n) :
      (s : Bits n) ⬝ᵥ t.h (u + v) =
        (s : Bits n) ⬝ᵥ t.h u + (s : Bits n) ⬝ᵥ t.h v + (s : Bits n) ⬝ᵥ t.h 0 +
          u ⬝ᵥ ((Q + Qᵀ) *ᵥ v) := by
    simp only [hzero, hq, dotProduct_add, add_dotProduct, mulVec_add, add_mulVec,
      dotProduct_transpose_mulVec]
    linear_combination -bit_add_self c
  have hpolar : Matrix.of (fun i j => (s : Bits n) ⬝ᵥ polarAt t.h i j) = Q + Qᵀ := by
    ext i j
    simp only [Matrix.of_apply, polarAt, dotProduct_add]
    rw [hsep (basisBit i) (basisBit j)]
    simp only [basisBit, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
    linear_combination bit_add_self ((s : Bits n) ⬝ᵥ t.h (Pi.single i 1)) +
      bit_add_self ((s : Bits n) ⬝ᵥ t.h (Pi.single j 1)) + bit_add_self ((s : Bits n) ⬝ᵥ t.h 0)
  have hdiag : (s : Bits n) ⬝ᵥ (x * y) = x ⬝ᵥ (Matrix.diagonal (s : Bits n) *ᵥ y) := by
    simp only [dotProduct, Pi.mul_apply, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← phase_add, ← phase_add]
  apply phase_eq_of_sum_eq
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  change (s : Bits n) ⬝ᵥ discrepancy t x y =
    ((s : Bits n) ⬝ᵥ (t.f x + t.h x + t.h 0) + (s : Bits n) ⬝ᵥ (t.g y + t.h y)) +
      x ⬝ᵥ (scalarPencil t.h s *ᵥ y)
  rw [scalarPencil, hpolar]
  simp only [discrepancy, dotProduct_add, add_mulVec, hsep x y, hdiag]
  abel

private theorem filtered_orth {n m : ℕ} (D : Submodule F₂ (Bits n))
    (e : D ≃ₗ[F₂] Bits m) (z : Bits n) :
    (if z = 0 then (2 : ℝ) ^ m else 0) ≤ ∑ a : Bits m, phase (((e.symm a : D) : Bits n) * z) := by
  classical
  let L : Bits m →ₗ[F₂] F₂ := ((dotProductBilin F₂ F₂).flip z).comp
    (D.subtype.comp e.symm.toLinearMap)
  let v : Bits m := fun i => L (basisBit i)
  have heq (a : Bits m) : phase (((e.symm a : D) : Bits n) * z) = phase (a * v) := by
    apply phase_eq_of_sum_eq
    exact linear_dot L a
  simp_rw [heq]
  rw [cube_orth]
  by_cases hz : z = 0
  · subst z
    have hz : v = 0 := by
      funext i
      change ((e.symm (basisBit i) : D) : Bits n) ⬝ᵥ (0 : Bits n) = 0
      exact dotProduct_zero _
    simp [hz]
  · simp only [if_neg hz]
    split_ifs <;> positivity

private theorem filtered_fourier {n m : ℕ} (t : Strategy n) (D : Submodule F₂ (Bits n))
    (e : D ≃ₗ[F₂] Bits m) :
    (2 : ℝ) ^ m * (wins t).card ≤
      ∑ a : Bits m, ∑ x : Bits n, ∑ y : Bits n, phase (((e.symm a : D) : Bits n) * discrepancy t x y) := by
  classical
  calc
    _ = ∑ x : Bits n, ∑ y : Bits n,
        if discrepancy t x y = 0 then (2 : ℝ) ^ m else 0 := by
      rw [← Fintype.sum_prod_type (fun z : Bits n × Bits n =>
        if discrepancy t z.1 z.2 = 0 then (2 : ℝ) ^ m else 0)]
      simp [discrepancy, cube_cancel, wins, ← Finset.sum_filter, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x : Bits n, ∑ y : Bits n, ∑ a : Bits m,
        phase (((e.symm a : D) : Bits n) * discrepancy t x y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => filtered_orth D e (discrepancy t x y)
    _ = ∑ x : Bits n, ∑ a : Bits m, ∑ y : Bits n,
        phase (((e.symm a : D) : Bits n) * discrepancy t x y) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem third_degreeFilter_probability {n : ℕ} (t : Strategy n) :
    ((wins t).card : ℝ) / 4 ^ n ≤ GHZAffineCover.base ^ Module.finrank F₂ (degreeFilter t.h) := by
  let D := degreeFilter t.h
  let d := Module.finrank F₂ D
  obtain ⟨p, e, hp, he⟩ := exists_coordinate_equiv D
  let M (a : Bits d) := (scalarPencil t.h (e.symm a)).submatrix p p
  let weight : ℝ := Real.sqrt (1 / 2)
  have hWeight₀ : 0 ≤ weight := Real.sqrt_nonneg _
  have hWeight₁ : weight ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hsymm (a : Bits d) (i j : Fin d) : M a i j = M a j i :=
    scalarPencil_symm t.h (e.symm a) (p i) (p j)
  have hdiag (a : Bits d) (i : Fin d) : M a i i = a i := by
    exact (scalarPencil_diag t.h (e.symm a) (p i)).trans
      ((he (e.symm a) i).symm.trans (congrFun (e.apply_symm_apply a) i))
  have hmoment := average_pow_rank_le M hsymm hdiag (compressedPencil_affine t.h D e p hp he)
    weight hWeight₀ hWeight₁
  rw [Fintype.card_fin, show (1 + weight) / 2 = GHZAffineCover.base from rank_base] at hmoment
  have hmoment' := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ d)).mp hmoment
  have hterm (a : Bits d) :
      (∑ x : Bits n, ∑ y : Bits n, phase (((e.symm a : D) : Bits n) * discrepancy t x y)) ≤
        (2 : ℝ) ^ (2 * n) * weight ^ (M a).rank := by
    let s : D := e.symm a
    have hrank : (M a).rank ≤ (scalarPencil t.h s).rank := (scalarPencil t.h s).rank_submatrix_le p p
    simp_rw [scalar_quadratic_phase t (e.symm a)]
    refine (le_abs_self _).trans ((abs_walsh_bilinear_le (scalarPencil t.h s)
      (fun x => phase ((s : Bits n) * (t.f x + t.h x + t.h 0)))
      (fun y => phase ((s : Bits n) * (t.g y + t.h y)))
      (fun _ => phase_sq _) (fun _ => phase_sq _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hWeight₀ hWeight₁ hrank) (by positivity)
  change ((wins t).card : ℝ) / 4 ^ n ≤ GHZAffineCover.base ^ d
  apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ) ^ n)).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ d)).mp
  calc
    _ ≤ ∑ a : Bits d, ∑ x : Bits n, ∑ y : Bits n,
        phase (((e.symm a : D) : Bits n) * discrepancy t x y) := filtered_fourier t D e
    _ ≤ (2 : ℝ) ^ (2 * n) * ∑ a : Bits d, weight ^ (M a).rank := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hterm a
    _ ≤ (2 : ℝ) ^ (2 * n) * (GHZAffineCover.base ^ d * 2 ^ d) :=
      mul_le_mul_of_nonneg_left hmoment' (by positivity)
    _ = _ := by rw [pow_mul]; norm_num; ring

/-- The exponent in the quadratic Fourier bound is the dimension of the scalar degree
filter for any chosen player. The responses of the other players are arbitrary. -/
theorem degreeFilter_probability {n : ℕ} (t : Strategy n) (h : Bits n → Bits n)
    (hh : h = t.f ∨ h = t.g ∨ h = t.h) :
    ((wins t).card : ℝ) / 4 ^ n ≤ GHZAffineCover.base ^ Module.finrank F₂ (degreeFilter h) := by
  rcases hh with rfl | rfl | rfl
  · have hcount : ((wins t).card : ℝ) ≤ (wins (swapX t)).card := by exact_mod_cast first_to_third t
    exact (div_le_div_of_nonneg_right hcount (by positivity)).trans
      (third_degreeFilter_probability (swapX t))
  · have hcount : ((wins t).card : ℝ) ≤ (wins (swapY t)).card := by exact_mod_cast second_to_third t
    exact (div_le_div_of_nonneg_right hcount (by positivity)).trans
      (third_degreeFilter_probability (swapY t))
  · exact third_degreeFilter_probability t

/-- A lower winning rate forces a lower fraction of high-degree coefficient dimensions. -/
theorem highCoefficient_fraction_lower {n : ℕ} (t : Strategy n) (h : Bits n → Bits n)
    (hh : h = t.f ∨ h = t.g ∨ h = t.h) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (hw : r ^ n ≤ ((wins t).card : ℝ) / 4 ^ n) :
    1 - Real.log r / Real.log GHZAffineCover.base ≤
      (Module.finrank F₂ (highCoefficientSpan h) : ℝ) / n := by
  have hdim : Module.finrank F₂ (highCoefficientSpan h) ≤ n := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (highCoefficientSpan h)
  have hbase : GHZAffineCover.base < 1 := base_lt_gaussian.trans (by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])
  have hlogNeg := Real.log_neg (by unfold GHZAffineCover.base; positivity) hbase
  have hlog := Real.log_le_log (pow_pos hr n) (hw.trans (degreeFilter_probability t h hh))
  rw [Real.log_pow, Real.log_pow, finrank_degreeFilter, Nat.cast_sub hdim] at hlog
  have hdiv := (le_div_iff_of_neg hlogNeg).mpr hlog
  rw [mul_div_assoc] at hdiv
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  rw [sub_mul, one_mul, mul_comm (Real.log r / Real.log GHZAffineCover.base)]
  linarith only [hdiv]

private theorem optimalWinningRate (t : (n : ℕ) → Strategy n)
    (opt : ∀ n, (wins (t n)).card = GHZRate.W n)
    {r : ℝ} (hr : 0 < r) (hlim : r < Real.sqrt 3 / 2) :
    ∀ᶠ n in Filter.atTop, r ^ n ≤ ((wins (t n)).card : ℝ) / 4 ^ n := by
  have ev := (tendsto_order.mp GHZRate.rho_limit).1 r
    (hlim.trans_le GHZGaussianRate.sqrt_three_div_two_le_rho)
  filter_upwards [ev, Filter.eventually_gt_atTop 0] with n hn hp
  rw [opt]
  have hpow := pow_le_pow_left₀ hr.le hn.le n
  simpa only [one_div, Real.rpow_inv_natCast_pow
    (by positivity : 0 ≤ (GHZRate.W n : ℝ) / 4 ^ n)
    (by omega : n ≠ 0)] using hpow

/-- A sequence with lower exponential winning rate at least `r₀` meets the
corresponding lower limit for the high-degree dimension fraction. -/
theorem highCoefficient_liminf (t : (n : ℕ) → Strategy n)
    (h : (n : ℕ) → Bits n → Bits n)
    (hh : ∀ n, h n = (t n).f ∨ h n = (t n).g ∨ h n = (t n).h)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (rate : ∀ r, 0 < r → r < r₀ → ∀ᶠ n in Filter.atTop,
      r ^ n ≤ ((wins (t n)).card : ℝ) / 4 ^ n) :
    1 - Real.log r₀ / Real.log GHZAffineCover.base ≤
      Filter.liminf (fun n => (Module.finrank F₂ (highCoefficientSpan (h n)) : ℝ) / n)
        Filter.atTop := by
  let f (n : ℕ) : ℝ := (Module.finrank F₂ (highCoefficientSpan (h n)) : ℝ) / n
  change 1 - Real.log r₀ / Real.log GHZAffineCover.base ≤ Filter.liminf f Filter.atTop
  have hbounded : ∀ n, f n ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [f, hn]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0 : ℝ) < n)).mpr
      rw [one_mul]
      exact_mod_cast (show Module.finrank F₂ (highCoefficientSpan (h n)) ≤ n by
        simpa only [Module.finrank_pi, Fintype.card_fin] using
          Submodule.finrank_le (highCoefficientSpan (h n)))
  have hcontinuous : ContinuousAt (fun r => 1 - Real.log r / Real.log GHZAffineCover.base) r₀ :=
    continuousAt_const.sub ((Real.continuousAt_log hr₀.ne').div_const _)
  have hpos : ∀ᶠ r in 𝓝[<] r₀, 0 < r := (lt_mem_nhds hr₀).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ r in 𝓝[<] r₀, r < r₀ := self_mem_nhdsWithin
  apply le_of_tendsto (hcontinuous.continuousWithinAt (s := Set.Iio r₀))
  filter_upwards [hpos, hlt] with r hr hrlt
  apply Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop hbounded)
  filter_upwards [rate r hr hrlt, Filter.eventually_gt_atTop 0] with n hn hp
  exact highCoefficient_fraction_lower (t n) (h n) (hh n) hp hr hn

/-- The Gaussian winning-rate lower bound forces a positive limiting fraction of
high-degree coefficient dimensions in each response of optimal play. -/
theorem optimal_highCoefficient_liminf (t : (n : ℕ) → Strategy n)
    (h : (n : ℕ) → Bits n → Bits n)
    (hh : ∀ n, h n = (t n).f ∨ h n = (t n).g ∨ h n = (t n).h)
    (opt : ∀ n, (wins (t n)).card = GHZRate.W n) :
    1 - Real.log (Real.sqrt 3 / 2) / Real.log GHZAffineCover.base ≤
      Filter.liminf (fun n => (Module.finrank F₂ (highCoefficientSpan (h n)) : ℝ) / n)
        Filter.atTop :=
  highCoefficient_liminf t h hh (by positivity) fun _ hr hlim => optimalWinningRate t opt hr hlim

end SumDifference.GHZQuadraticFilter
