/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.RationalPair

/-! Rational invertible 2 by 2 matrices and their complete projective slope action.
Finite poles and infinity are included. -/
noncomputable section
open scoped BigOperators Classical
namespace Foundations.Entropy

/-- Matrix entries with the conventional nonzero determinant hypothesis. -/
@[ext] structure RationalGL2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  det_ne_zero : a*d-b*c ≠ 0

namespace RationalGL2

def det (A : RationalGL2) := A.a*A.d-A.b*A.c

def toMatrix (A : RationalGL2) : Matrix (Fin 2) (Fin 2) ℚ := !![A.a,A.b;A.c,A.d]

def ofMatrix (M : Matrix (Fin 2) (Fin 2) ℚ) (hM : M.det ≠ 0) : RationalGL2 :=
  ⟨M 0 0,M 0 1,M 1 0,M 1 1,by simpa [Matrix.det_fin_two] using hM⟩

@[simp] theorem toMatrix_ofMatrix (M : Matrix (Fin 2) (Fin 2) ℚ) (hM) :
    (ofMatrix M hM).toMatrix = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl

instance : One RationalGL2 := ⟨⟨1,0,0,1,by norm_num⟩⟩

instance : Mul RationalGL2 := ⟨fun A B =>
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d,
   A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d, by
    have h : (A.a*B.a+A.b*B.c)*(A.c*B.b+A.d*B.d) -
        (A.a*B.b+A.b*B.d)*(A.c*B.a+A.d*B.c) = (A.a*A.d-A.b*A.c)*(B.a*B.d-B.b*B.c) := by ring
    rw [h]
    exact mul_ne_zero A.det_ne_zero B.det_ne_zero⟩⟩

instance : Inv RationalGL2 := ⟨fun A =>
  ⟨A.d/A.det, -A.b/A.det, -A.c/A.det, A.a/A.det, by
    have hd : A.det ≠ 0 := A.det_ne_zero
    have he : A.d/A.det*(A.a/A.det)-(-A.b/A.det)*(-A.c/A.det) = A.det⁻¹ := by
      dsimp [det] at *
      field_simp
      <;> ring
    rw [he]
    exact inv_ne_zero hd⟩⟩

@[simp] theorem a_one : (1 : RationalGL2).a = 1 := rfl
@[simp] theorem b_one : (1 : RationalGL2).b = 0 := rfl
@[simp] theorem c_one : (1 : RationalGL2).c = 0 := rfl
@[simp] theorem d_one : (1 : RationalGL2).d = 1 := rfl
@[simp] theorem a_mul (A B : RationalGL2) : (A*B).a = A.a*B.a+A.b*B.c := rfl
@[simp] theorem b_mul (A B : RationalGL2) : (A*B).b = A.a*B.b+A.b*B.d := rfl
@[simp] theorem c_mul (A B : RationalGL2) : (A*B).c = A.c*B.a+A.d*B.c := rfl
@[simp] theorem d_mul (A B : RationalGL2) : (A*B).d = A.c*B.b+A.d*B.d := rfl
@[simp] theorem a_inv (A : RationalGL2) : A⁻¹.a = A.d/A.det := rfl
@[simp] theorem b_inv (A : RationalGL2) : A⁻¹.b = -A.b/A.det := rfl
@[simp] theorem c_inv (A : RationalGL2) : A⁻¹.c = -A.c/A.det := rfl
@[simp] theorem d_inv (A : RationalGL2) : A⁻¹.d = A.a/A.det := rfl

@[simp] theorem mul_inv (A : RationalGL2) : A * A⁻¹ = 1 := by
  ext <;> simp only [a_mul,b_mul,c_mul,d_mul,a_inv,b_inv,c_inv,d_inv,a_one,b_one,c_one,d_one]
  all_goals field_simp [det, A.det_ne_zero]
  all_goals dsimp [det]
  all_goals ring

@[simp] theorem inv_mul (A : RationalGL2) : A⁻¹ * A = 1 := by
  ext <;> simp only [a_mul,b_mul,c_mul,d_mul,a_inv,b_inv,c_inv,d_inv,a_one,b_one,c_one,d_one]
  all_goals field_simp [det, A.det_ne_zero]
  all_goals dsimp [det]
  all_goals ring

@[simp] theorem toMatrix_mul (A B : RationalGL2) : (A*B).toMatrix = A.toMatrix * B.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  <;> rfl

/-- Matrices act on coordinate columns. -/
def pair (A : RationalGL2) (z : ℚ × ℚ) : ℚ × ℚ :=
  (A.a*z.1+A.b*z.2,A.c*z.1+A.d*z.2)

/-- The coordinate-column action agrees with the matrix-vector product. -/
theorem pair_ofMatrix (M : Matrix (Fin 2) (Fin 2) ℚ) (hM) (z : ℚ × ℚ) :
    (ofMatrix M hM).pair z = ((M.mulVec ![z.1,z.2]) 0,(M.mulVec ![z.1,z.2]) 1) := by
  ext <;> simp [pair,ofMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Slope rows act on the right. -/
def row (A : RationalGL2) (z : ℚ × ℚ) : ℚ × ℚ :=
  (z.1*A.a+z.2*A.c,z.1*A.b+z.2*A.d)

@[simp] theorem pair_one (z : ℚ × ℚ) : pair 1 z = z := by simp [pair]
@[simp] theorem row_one (z : ℚ × ℚ) : row 1 z = z := by simp [row]

theorem pair_mul (A B : RationalGL2) (z : ℚ × ℚ) : pair (A*B) z = pair A (pair B z) := by
  ext <;> simp only [pair,a_mul,b_mul,c_mul,d_mul] <;> ring

theorem row_mul (A B : RationalGL2) (z : ℚ × ℚ) : row (A*B) z = row B (row A z) := by
  ext <;> simp only [row,a_mul,b_mul,c_mul,d_mul] <;> ring

theorem pair_bijective (A : RationalGL2) : Function.Bijective A.pair := by
  have h1 : Function.LeftInverse A⁻¹.pair A.pair := fun z => by rw [← pair_mul, inv_mul, pair_one]
  have h2 : Function.RightInverse A⁻¹.pair A.pair := fun z => by rw [← pair_mul, mul_inv, pair_one]
  exact ⟨h1.injective,h2.surjective⟩

theorem row_ne_zero (A : RationalGL2) (z : ℚ × ℚ) (hz : z ≠ (0,0)) : A.row z ≠ (0,0) := by
  intro he
  have h := congrArg A⁻¹.row he
  rw [← row_mul, mul_inv, row_one] at h
  exact hz (by simpa [row] using h)

end RationalGL2

/-- Normalized row for a finite or infinite slope. -/
def slopeRow : Slope → ℚ × ℚ
  | ⊤ => (0,1)
  | (r : ℚ) => (1,r)

def rowSlope (z : ℚ × ℚ) : Slope := if z.1 = 0 then ⊤ else (z.2/z.1 : ℚ)
def rowScale (z : ℚ × ℚ) : ℚ := if z.1 = 0 then z.2 else z.1

theorem slopeRow_ne_zero (r : Slope) : slopeRow r ≠ (0,0) := by
  induction r using WithTop.recTopCoe <;> simp [slopeRow]

@[simp] theorem rowSlope_slopeRow (r : Slope) : rowSlope (slopeRow r) = r := by
  induction r using WithTop.recTopCoe <;> simp [rowSlope, slopeRow]

theorem rowScale_ne_zero (z : ℚ × ℚ) (hz : z ≠ (0,0)) : rowScale z ≠ 0 := by
  by_cases h : z.1 = 0
  · simp only [rowScale, if_pos h]
    exact fun he => hz (Prod.ext h he)
  · simp [rowScale,h]

/-- Exact normalization of each nonzero row. -/
theorem row_normalize (z : ℚ × ℚ) : z = scalePair (rowScale z) (slopeRow (rowSlope z)) := by
  by_cases h : z.1 = 0
  · ext <;> simp [rowScale,rowSlope,slopeRow,scalePair,h]
  · ext <;> simp [rowScale,rowSlope,slopeRow,scalePair,h, mul_div_cancel₀]

theorem rowSlope_scale (c : ℚ) (hc : c ≠ 0) (z : ℚ × ℚ) :
    rowSlope (scalePair c z) = rowSlope z := by
  by_cases h : z.1 = 0
  · simp [rowSlope,scalePair,h]
  · simp [rowSlope,scalePair,h,hc, mul_div_mul_left]

namespace RationalGL2

def slope (A : RationalGL2) (r : Slope) : Slope := rowSlope (A.row (slopeRow r))
def factor (A : RationalGL2) (r : Slope) : ℚ := rowScale (A.row (slopeRow r))

theorem factor_ne_zero (A : RationalGL2) (r : Slope) : A.factor r ≠ 0 :=
  rowScale_ne_zero _ (A.row_ne_zero _ (slopeRow_ne_zero r))

theorem row_scale (A : RationalGL2) (c : ℚ) (z : ℚ × ℚ) :
    A.row (scalePair c z) = scalePair c (A.row z) := by
  ext <;> dsimp [row,scalePair] <;> ring

@[simp] theorem slope_one (r : Slope) : (1 : RationalGL2).slope r = r := by simp [slope]

/-- The action order is reversed: rows multiply on the right. -/
theorem slope_mul (A B : RationalGL2) (r : Slope) : (A*B).slope r = B.slope (A.slope r) := by
  unfold slope
  conv_lhs => rw [row_mul, row_normalize (A.row (slopeRow r)), row_scale]
  exact rowSlope_scale _ (A.factor_ne_zero r) _

@[simp] theorem slope_inv_slope (A : RationalGL2) (r : Slope) : A⁻¹.slope (A.slope r) = r := by
  rw [← slope_mul, mul_inv, slope_one]
@[simp] theorem slope_slope_inv (A : RationalGL2) (r : Slope) : A.slope (A⁻¹.slope r) = r := by
  rw [← slope_mul, inv_mul, slope_one]

theorem slope_bijective (A : RationalGL2) : Function.Bijective A.slope :=
  ⟨Function.LeftInverse.injective (slope_inv_slope A),
    Function.RightInverse.surjective (slope_slope_inv A)⟩

/-- Exact scalar identity, including finite poles and the point at infinity. -/
theorem projection_pair (A : RationalGL2) (r : Slope) (z : ℚ × ℚ) :
    projection r (A.pair z) = A.factor r * projection (A.slope r) z := by
  have hn := row_normalize (A.row (slopeRow r))
  have hu := congrArg Prod.fst hn
  have hv := congrArg Prod.snd hn
  have he : ∀ s : Slope, ∀ w : ℚ × ℚ,
      projection s w = (slopeRow s).1*w.1+(slopeRow s).2*w.2 := by
    intro s w
    induction s using WithTop.recTopCoe <;> simp [projection,slopeRow]
  rw [he,he]
  change (slopeRow r).1*(A.a*z.1+A.b*z.2)+(slopeRow r).2*(A.c*z.1+A.d*z.2) = _
  dsimp [scalePair] at hu hv
  change (slopeRow r).1*A.a+(slopeRow r).2*A.c = A.factor r*(slopeRow (A.slope r)).1 at hu
  change (slopeRow r).1*A.b+(slopeRow r).2*A.d = A.factor r*(slopeRow (A.slope r)).2 at hv
  calc
    _ = ((slopeRow r).1*A.a+(slopeRow r).2*A.c)*z.1 +
        ((slopeRow r).1*A.b+(slopeRow r).2*A.d)*z.2 := by ring
    _ = _ := by rw [hu,hv]; ring

end RationalGL2
end Foundations.Entropy
