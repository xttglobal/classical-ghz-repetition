/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZAffineCover
import SumDifference.GHZQuadraticPencil
import Mathlib.FieldTheory.Finiteness

/-! The repeated GHZ winning probability when one deterministic response is quadratic. -/

noncomputable section
open Finset Matrix

namespace SumDifference.GHZQuadraticResponse

open EndpointGHZ GHZAffineCover

private theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, Fintype.card_pi, ZMod.card]

private theorem matrix_fibre_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (y : Bits n) :
    (∑ z : Bits n, if M *ᵥ y = M *ᵥ z then (1 : ℝ) else 0) = 2 ^ (n - M.rank) := by
  classical
  let L := M.mulVecLin
  have hdim := L.finrank_range_add_finrank_ker
  change M.rank + Module.finrank (ZMod 2) L.ker = Module.finrank (ZMod 2) (Bits n) at hdim
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  have hcard : Fintype.card L.ker = 2 ^ (n - M.rank) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    congr 1
    omega
  have hshift (z : Bits n) : (M *ᵥ y = M *ᵥ (y + z)) ↔ z ∈ L.ker := by
    change (L y = L (y + z)) ↔ L z = 0
    rw [map_add]
    exact ⟨fun h => add_left_cancel (h.symm.trans (add_zero _).symm), by simp_all⟩
  rw [← Equiv.sum_comp (Equiv.addLeft y) (fun z : Bits n =>
    if M *ᵥ y = M *ᵥ z then (1 : ℝ) else 0)]
  change (∑ z : Bits n, if M *ᵥ y = M *ᵥ (y + z) then (1 : ℝ) else 0) = _
  simp_rw [hshift]
  rw [← Finset.sum_filter]
  have hf : ((Finset.univ : Finset (Bits n)).filter (· ∈ L.ker)).card = Fintype.card L.ker := by
    rw [Fintype.card_subtype]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hf, hcard, Nat.cast_pow, Nat.cast_ofNat]

private theorem matrix_orth {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (y z : Bits n) :
    ∑ x : Bits n, phase (x * (M *ᵥ y)) * phase (x * (M *ᵥ z)) =
      if M *ᵥ y = M *ᵥ z then (2 : ℝ) ^ n else 0 := by
  classical
  simp_rw [← phase_add, ← mul_add]
  simp only [cube_orth, cube_cancel]

private theorem character_energy {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (b : Bits n → ℝ) (hb : ∀ y, b y ^ 2 = 1) :
    (∑ x : Bits n, (∑ y : Bits n, b y * phase (x * (M *ᵥ y))) ^ 2) ≤
      (2 : ℝ) ^ (2 * n) * 2 ^ (n - M.rank) := by
  classical
  have expand (x : Bits n) : (∑ y : Bits n, b y * phase (x * (M *ᵥ y))) ^ 2 =
      ∑ y : Bits n, ∑ z : Bits n, (b y * b z) *
        (phase (x * (M *ᵥ y)) * phase (x * (M *ᵥ z))) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  have inner (y : Bits n) : (∑ x : Bits n, ∑ z : Bits n, (b y * b z) *
      (phase (x * (M *ᵥ y)) * phase (x * (M *ᵥ z)))) ≤
      (2 : ℝ) ^ n * 2 ^ (n - M.rank) := by
    rw [Finset.sum_comm, ← matrix_fibre_sum M y, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    rw [← Finset.mul_sum, matrix_orth]
    split_ifs
    · have hbmul : b y * b z ≤ 1 := by
        nlinarith only [hb y, hb z, sq_nonneg (b y - b z)]
      simpa only [mul_one, one_mul] using
        mul_le_mul_of_nonneg_right hbmul (by positivity : 0 ≤ (2 : ℝ) ^ n)
    · simp
  refine (Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => inner y)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, two_mul, pow_add, mul_assoc, le_rfl]

/-- The Walsh sum of a bilinear character with arbitrary real signs on the two inputs
is bounded in absolute value by the cube size squared times `2^(-rank/2)`. -/
theorem abs_walsh_bilinear_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (a b : Bits n → ℝ) (ha : ∀ x, a x ^ 2 = 1) (hb : ∀ y, b y ^ 2 = 1) :
    |∑ x : Bits n, ∑ y : Bits n, a x * b y * phase (x * (M *ᵥ y))| ≤
      (2 : ℝ) ^ (2 * n) * (Real.sqrt (1 / 2)) ^ M.rank := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
    (fun x : Bits n => ∑ y : Bits n, b y * phase (x * (M *ᵥ y)))
  simp only [ha, Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat] at hcs
  have henergy := mul_le_mul_of_nonneg_left (character_energy M b hb)
    (by positivity : 0 ≤ (2 : ℝ) ^ n)
  have hrank : M.rank ≤ n := by simpa using M.rank_le_card_width
  have hsquare : ((2 : ℝ) ^ (2 * n) * (Real.sqrt (1 / 2)) ^ M.rank) ^ 2 =
      2 ^ n * (2 ^ (2 * n) * 2 ^ (n - M.rank)) := by
    have hWeight : ((Real.sqrt (1 / 2)) ^ M.rank) ^ 2 = ((1 : ℝ) / 2) ^ M.rank := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [mul_pow, hWeight, ← pow_mul,
      show 2 * n * 2 = n + (2 * n + (n - M.rank)) + M.rank by omega,
      pow_add, div_pow, ← mul_div_assoc, one_pow, mul_one,
      mul_div_cancel_right₀ _ (by positivity), pow_add, pow_add]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, hsquare]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact hcs.trans henergy

private abbrev BitMatrix (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

/-- A response has Boolean degree at most two if all of its coordinates are a constant,
a linear form and a quadratic form. Diagonal terms of the quadratic form are linear on
bits, so this is the usual multilinear Boolean degree bound. -/
def Quadratic {n : ℕ} (h : Bits n → Bits n) : Prop :=
  ∃ (c : Bits n) (A : BitMatrix n) (Q : Fin n → BitMatrix n),
    ∀ x k, h x k = c k + (A *ᵥ x) k + x ⬝ᵥ (Q k *ᵥ x)

private theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private def polarMatrices {n : ℕ} (Q : Fin n → BitMatrix n) (s : Bits n) : BitMatrix n :=
  ∑ k, s k • (Q k + (Q k)ᵀ)

private def pencil {n : ℕ} (Q : Fin n → BitMatrix n) (s : Bits n) : BitMatrix n :=
  Matrix.diagonal s + polarMatrices Q s

private theorem pencil_diag {n : ℕ} (Q : Fin n → BitMatrix n) (s : Bits n) (i : Fin n) :
    pencil Q s i i = s i := by
  simp [pencil, polarMatrices, Matrix.sum_apply, bit_add_self]

private theorem pencil_symm {n : ℕ} (Q : Fin n → BitMatrix n) (s : Bits n) (i j : Fin n) :
    pencil Q s i j = pencil Q s j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [pencil, polarMatrices, Matrix.add_apply, Matrix.diagonal_apply, if_neg hij,
      if_neg (Ne.symm hij), zero_add, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [add_comm]

private theorem pencil_affine {n : ℕ} (Q : Fin n → BitMatrix n) (i j : Fin n) :
    ∃ b : ZMod 2, ∃ a : Bits n, ∀ s, pencil Q s i j = b + ∑ k, a k * s k := by
  classical
  by_cases hij : i = j
  · subst j
    refine ⟨0, fun k => if k = i then 1 else 0, ?_⟩
    intro s
    rw [pencil_diag]
    simp [ite_mul]
  · refine ⟨0, fun k => Q k i j + Q k j i, ?_⟩
    intro s
    simp [pencil, polarMatrices, Matrix.sum_apply, hij, mul_comm, mul_add]

private theorem quadratic_separate {n : ℕ} {h : Bits n → Bits n} {c : Bits n}
    {A : BitMatrix n} {Q : Fin n → BitMatrix n}
    (hh : ∀ x k, h x k = c k + (A *ᵥ x) k + x ⬝ᵥ (Q k *ᵥ x))
    (x y : Bits n) (k : Fin n) :
    h (x + y) k = h x k + h y k + c k + x ⬝ᵥ ((Q k + (Q k)ᵀ) *ᵥ y) := by
  simp only [hh, mulVec_add, dotProduct_add, add_dotProduct, add_mulVec, Pi.add_apply,
    dotProduct_transpose_mulVec]
  linear_combination -bit_add_self (c k)

def discrepancy {n : ℕ} (t : Strategy n) (x y : Bits n) : Bits n :=
  t.f x + t.g y + t.h (x + y) + x * y

private theorem winning_fourier {n : ℕ} (t : Strategy n) :
    (2 : ℝ) ^ n * (wins t).card =
      ∑ s : Bits n, ∑ x : Bits n, ∑ y : Bits n, phase (s * discrepancy t x y) := by
  classical
  have horth (x y : Bits n) :
      (∑ s : Bits n, phase (s * discrepancy t x y)) =
        if t.f x + t.g y + t.h (x + y) = x * y then (2 : ℝ) ^ n else 0 := by
    simp only [cube_orth, discrepancy, cube_cancel]
  calc
    _ = ∑ x : Bits n, ∑ y : Bits n,
          if t.f x + t.g y + t.h (x + y) = x * y then (2 : ℝ) ^ n else 0 := by
      rw [← Fintype.sum_prod_type (fun z : Bits n × Bits n =>
        if t.f z.1 + t.g z.2 + t.h (z.1 + z.2) = z.1 * z.2 then (2 : ℝ) ^ n else 0)]
      simp [wins, ← Finset.sum_filter, nsmul_eq_mul, mul_comm]
    _ = ∑ x : Bits n, ∑ y : Bits n, ∑ s : Bits n, phase (s * discrepancy t x y) := by
      simp_rw [horth]
    _ = ∑ x : Bits n, ∑ s : Bits n, ∑ y : Bits n, phase (s * discrepancy t x y) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem quadratic_phase {n : ℕ} (t : Strategy n) {c : Bits n}
    {A : BitMatrix n} {Q : Fin n → BitMatrix n}
    (hh : ∀ x k, t.h x k = c k + (A *ᵥ x) k + x ⬝ᵥ (Q k *ᵥ x))
    (s x y : Bits n) :
    phase (s * discrepancy t x y) =
      phase (s * (t.f x + t.h x + c)) * phase (s * (t.g y + t.h y)) *
        phase (x * (pencil Q s *ᵥ y)) := by
  let cross : Bits n := fun k => x ⬝ᵥ ((Q k + (Q k)ᵀ) *ᵥ y)
  have hsplit : discrepancy t x y =
      (t.f x + t.h x + c) + (t.g y + t.h y) + (cross + x * y) := by
    funext k
    simp only [discrepancy, Pi.add_apply, quadratic_separate hh x y k, cross]
    abel
  have hpolar : s ⬝ᵥ cross = x ⬝ᵥ (polarMatrices Q s *ᵥ y) := by
    simp only [polarMatrices, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    rfl
  have hdiag : s ⬝ᵥ (x * y) = x ⬝ᵥ (Matrix.diagonal s *ᵥ y) := by
    simp only [dotProduct, Pi.mul_apply, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, mul_add, mul_add, phase_add, phase_add]
  congr 1
  apply phase_eq_of_sum_eq
  change s ⬝ᵥ (cross + x * y) = x ⬝ᵥ (pencil Q s *ᵥ y)
  rw [dotProduct_add, hpolar, hdiag, pencil, add_mulVec, dotProduct_add, add_comm]

theorem rank_base : ((1 + Real.sqrt (1 / 2)) / 2 : ℝ) = GHZAffineCover.base := by
  rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show Real.sqrt 4 = 2 by norm_num, GHZAffineCover.base]
  ring

private theorem third_quadratic_probability {n : ℕ} (t : Strategy n) (h : Quadratic t.h) :
    ((wins t).card : ℝ) / 4 ^ n ≤ GHZAffineCover.base ^ n := by
  obtain ⟨c, A, Q, hh⟩ := h
  let weight : ℝ := Real.sqrt (1 / 2)
  have hWeight₀ : 0 ≤ weight := Real.sqrt_nonneg _
  have hWeight₁ : weight ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hmoment := GHZQuadraticPencil.average_pow_rank_le (pencil Q)
    (pencil_symm Q) (pencil_diag Q) (pencil_affine Q) weight hWeight₀ hWeight₁
  rw [Fintype.card_fin, show (1 + weight) / 2 = GHZAffineCover.base from rank_base] at hmoment
  have hmoment' := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp hmoment
  have hterm (s : Bits n) :
      (∑ x : Bits n, ∑ y : Bits n, phase (s * discrepancy t x y)) ≤
        (2 : ℝ) ^ (2 * n) * weight ^ (pencil Q s).rank := by
    simp_rw [quadratic_phase t hh s]
    exact (le_abs_self _).trans (abs_walsh_bilinear_le (pencil Q s)
      (fun x => phase (s * (t.f x + t.h x + c))) (fun y => phase (s * (t.g y + t.h y)))
      (fun _ => phase_sq _) (fun _ => phase_sq _))
  apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ) ^ n)).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp
  calc
    _ = ∑ s : Bits n, ∑ x : Bits n, ∑ y : Bits n, phase (s * discrepancy t x y) := by
      exact winning_fourier t
    _ ≤ (2 : ℝ) ^ (2 * n) * ∑ s : Bits n, weight ^ (pencil Q s).rank := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hterm s
    _ ≤ (2 : ℝ) ^ (2 * n) * (GHZAffineCover.base ^ n * 2 ^ n) :=
      mul_le_mul_of_nonneg_left hmoment' (by positivity)
    _ = _ := by rw [pow_mul]; norm_num; ring

/-- If any one player's deterministic response is quadratic, the repeated classical GHZ
winning probability is at most `((2 + √2) / 4)^n`. The other responses are arbitrary. -/
theorem quadratic_probability {n : ℕ} (t : Strategy n)
    (h : Quadratic t.f ∨ Quadratic t.g ∨ Quadratic t.h) :
    ((wins t).card : ℝ) / 4 ^ n ≤ GHZAffineCover.base ^ n := by
  rcases h with h | h | h
  · have hcount : ((wins t).card : ℝ) ≤ (wins (swapX t)).card := by
      exact_mod_cast first_to_third t
    exact (div_le_div_of_nonneg_right hcount (by positivity)).trans
      (third_quadratic_probability (swapX t) h)
  · have hcount : ((wins t).card : ℝ) ≤ (wins (swapY t)).card := by
      exact_mod_cast second_to_third t
    exact (div_le_div_of_nonneg_right hcount (by positivity)).trans
      (third_quadratic_probability (swapY t) h)
  · exact third_quadratic_probability t h

end SumDifference.GHZQuadraticResponse
