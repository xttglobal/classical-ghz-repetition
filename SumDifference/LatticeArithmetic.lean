/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! Primitive-row unimodular completion, the arithmetic step of the primitive
lattice limit (Lemma 1.7 of the companion paper *Lower bounds for sum–difference exponents*). -/
namespace SumDifference.LatticeArithmetic

/-- Every primitive integer row extends to a matrix of determinant one. -/
theorem primitive_completion (a b : ℤ) (h : Int.gcd a b = 1) :
    ∃ c d : ℤ, a*d-b*c = 1 := by
  refine ⟨-Int.gcdB a b,Int.gcdA a b,?_⟩
  have he := Int.gcd_eq_gcd_ab a b
  rw [h] at he
  norm_num at he
  linarith

/-- The resulting change of integer coordinates has this explicit integer inverse. -/
theorem integer_inverse (a b c d : ℤ) (h : a*d-b*c = 1) (v w : ℤ) :
    d*(a*v+b*w)-b*(c*v+d*w) = v ∧
    -c*(a*v+b*w)+a*(c*v+d*w) = w := by
  constructor
  · calc
      _ = (a*d-b*c)*v := by ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = (a*d-b*c)*w := by ring
      _ = _ := by rw [h,one_mul]

/-- Reduced, nonexceptional rational outputs have Q ≥ 3, without enumeration. -/
theorem hexagonal_integer_ge_three (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    3 ≤ a^2-a*b+b^2 := by
  have h1 : 1 ≤ a^2 := by have hs := sq_pos_of_ne_zero ha; omega
  have h2 : 1 ≤ b^2 := by have hs := sq_pos_of_ne_zero hb; omega
  have h3 : 1 ≤ (a-b)^2 := by
    have hn : a-b ≠ 0 := sub_ne_zero.mpr hab
    have hs := sq_pos_of_ne_zero hn
    omega
  have hQ : 2 ≤ a^2-a*b+b^2 := by nlinarith
  have hmod : (a^2-a*b+b^2)%3 ≠ 2 := by
    have ha0 := Int.emod_nonneg a (by norm_num : (3 : ℤ) ≠ 0)
    have hb0 := Int.emod_nonneg b (by norm_num : (3 : ℤ) ≠ 0)
    have ha3 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 3)
    have hb3 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 3)
    interval_cases hA : a % 3 <;> interval_cases hB : b % 3 <;>
      norm_num [pow_two,Int.add_emod,Int.sub_emod,Int.mul_emod,hA,hB]
  omega

end SumDifference.LatticeArithmetic
