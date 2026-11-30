/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A normalized odd-dimensional spherical-cap integral is a binomial tail. -/
namespace SumDifference.GHZBallBinomial
open Finset Polynomial intervalIntegral
noncomputable section

def tail (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Ico k (2*k+1), bernsteinPolynomial ℝ (2*k+1) (j+1)

private theorem tail_derivative (k : ℕ) :
    (tail k).derivative = (↑(2*k+1:ℕ):ℝ[X]) * bernsteinPolynomial ℝ (2*k) k := by
  rw [tail, Polynomial.derivative_sum]
  simp_rw [bernsteinPolynomial.derivative_succ_aux]
  rw [← Finset.mul_sum]
  congr 1
  · push_cast; ring
  · simp_rw [←neg_sub (bernsteinPolynomial ℝ (2*k) (_+1)) (bernsteinPolynomial ℝ (2*k) _)]
    rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub _ (by omega)]
    simp [bernsteinPolynomial.eq_zero_of_lt]

private def coefficient (k : ℕ) : ℝ :=
  ((2*k+1:ℕ):ℝ) * ((2*k).choose k:ℝ)/(2*4^k)

private theorem tail_at_zero (k : ℕ) : (tail k).eval 0=0 := by
  simp [tail,Polynomial.eval_finsetSum,bernsteinPolynomial.eval_at_0]

private theorem tail_at_one (k : ℕ) : (tail k).eval 1=1 := by
  simp [tail,Polynomial.eval_finsetSum,bernsteinPolynomial.eval_at_1, Nat.le_mul_of_pos_left]

private theorem tail_chain (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (tail k).eval ((1-t)/2))
      (-(coefficient k)*(1-t^2)^k) t := by
  have h := ((tail k).hasDerivAt ((1-t)/2)).comp t
    (((hasDerivAt_id t).const_sub 1).div_const 2)
  apply h.congr_deriv
  rw [tail_derivative]
  simp only [bernsteinPolynomial,eval_mul,eval_natCast,eval_pow,eval_X,eval_sub,eval_one,
    show 2*k-k=k by omega]
  have alg : ((1-t)/2)*(1-((1-t)/2))=(1-t^2)/4 := by ring
  rw [show ((↑((2*k).choose k):ℝ)*((1-t)/2)^k*(1-((1-t)/2))^k) =
    ((2*k).choose k:ℝ)*((1-t^2)/4)^k by rw [mul_assoc,←mul_pow,alg]]
  simp only [coefficient,div_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem primitive (k : ℕ) (a : ℝ) :
    coefficient k * (∫ t in a..1, (1-t^2)^k) = (tail k).eval ((1-a)/2) := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=1)
    (fun t _ => tail_chain k t) ((by fun_prop : Continuous (fun t : ℝ => -(coefficient k)*(1-t^2)^k)).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at H
  norm_num [tail_at_zero] at H
  linarith

theorem cap_ratio (k : ℕ) :
    (∫ t in (1/2 : ℝ)..1, (1-t^2)^k) =
      (tail k).eval (1/4) * ∫ t in (-1:ℝ)..1, (1-t^2)^k := by
  have H := primitive k (-1)
  norm_num [tail_at_one] at H
  have J := primitive k (1/2)
  norm_num at J
  calc
    _ = (coefficient k*(∫ t in (1/2:ℝ)..1, (1-t^2)^k)) *
      (∫ t in (-1:ℝ)..1, (1-t^2)^k) := by
      rw [mul_right_comm, H, one_mul]
    _ = _ := by rw [J]

def numerator (k : ℕ) : ℕ :=
  ∑ j ∈ Ico k (2*k+1), (2*k+1).choose (j+1)*3^(2*k+1-(j+1))

theorem scaled_tail (k : ℕ) :
    (tail k).eval (1/4) * 4^(2*k+1) = (numerator k:ℝ) := by
  simp only [tail,Polynomial.eval_finsetSum,Finset.sum_mul,numerator,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply sum_congr rfl
  intro j hj
  have h : j+1≤2*k+1 := by have := (mem_Ico.mp hj).2; omega
  simp only [bernsteinPolynomial,eval_mul,eval_natCast,eval_pow,eval_X,eval_sub,eval_one]
  rw [show (1:ℝ)-1/4=3/4 by norm_num, div_pow, div_pow, one_pow]
  have hp : (4:ℝ)^(2*k+1)=4^(j+1)*4^(2*k+1-(j+1)) := by
    rw [←pow_add]; congr 1; omega
  rw [hp]; field_simp

end
end SumDifference.GHZBallBinomial
