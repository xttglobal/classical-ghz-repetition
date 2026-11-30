/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.ClassicalLower

/-! The fixed-weight classical endpoint on Gaussian laws.  The two
losses below separately measure failure of the sum/difference variance ratio
and failure of those two Gaussian projections to be independent. -/

noncomputable section
open MeasureTheory
open SumDifference.GaussianEntropy

namespace SumDifference.Endpoint

def beta : ℝ := Real.log 12 / Real.log 4

theorem beta_bounds : 5/3 < beta ∧ beta < 2 := by
  unfold beta
  constructor <;> linarith [GaussianLower.classical_constant_decimal.1,
    GaussianLower.classical_constant_decimal.2]

theorem beta_identity : (beta-1)*Real.log 4 = Real.log 3 := by
  have h4 := (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne'
  have h12 : Real.log (12 : ℝ) = Real.log 3 + Real.log 4 := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num
  unfold beta
  field_simp [h4]
  linarith

def score (b d j s v w : ℝ) : ℝ :=
  (2-b)*d + (b-1)*j - (b-4/3)*s - (2/3)*(v+w)

def gaussianScore (G : NondegenerateGaussianPair) : ℝ :=
  score beta (measureEntropy (G.law.map (rowMap (-1) 1)) volume)
    (measureEntropy G.law (volume.prod volume))
    (measureEntropy (G.law.map (rowMap 1 1)) volume)
    (measureEntropy (G.law.map (rowMap 0 1)) volume)
    (measureEntropy (G.law.map (rowMap 1 0)) volume)

namespace Shape

variable (S : Covariance)

def s := S.variance 1 1
def d := S.variance (-1) 1
def m := (S.x+S.y)/2
def A := 4*S.det/(s S*d S)
def B := S.x*S.y/(m S)^2

theorem s_pos : 0 < s S := S.variance_pos (by norm_num)
theorem d_pos : 0 < d S := S.variance_pos (by norm_num)
theorem m_pos : 0 < m S := by unfold m; linarith [S.x_pos,S.y_pos]
theorem A_pos : 0 < A S := div_pos (mul_pos (by norm_num) S.det_pos)
  (mul_pos (s_pos S) (d_pos S))
theorem B_pos : 0 < B S := div_pos (mul_pos S.x_pos S.y_pos) (sq_pos_of_pos (m_pos S))

theorem sum_sd : s S+d S = 4*m S := by unfold s d m Covariance.variance; ring

theorem A_le_one : A S ≤ 1 := by
  apply (div_le_one (mul_pos (s_pos S) (d_pos S))).2
  unfold s d Covariance.variance Covariance.det
  nlinarith [sq_nonneg (S.x-S.y)]

theorem A_le_B : A S ≤ B S := by
  apply (div_le_div_iff₀ (mul_pos (s_pos S) (d_pos S)) (sq_pos_of_pos (m_pos S))).2
  unfold s d m Covariance.det Covariance.variance
  nlinarith [sq_nonneg (S.z*(S.x-S.y))]

def varianceLoss := Real.log (d S/(3*m S)) + 1/3*Real.log (s S/m S)

theorem varianceLoss_nonpos : varianceLoss S ≤ 0 := by
  have hd := Real.log_le_sub_one_of_pos (div_pos (d_pos S) (mul_pos (by norm_num : (0:ℝ)<3) (m_pos S)))
  have hs := Real.log_le_sub_one_of_pos (div_pos (s_pos S) (m_pos S))
  have ht : d S/(3*m S)-1+1/3*(s S/m S-1) = 0 := by
    field_simp [(m_pos S).ne']
    linarith [sum_sd S]
  unfold varianceLoss
  linarith

theorem varianceLoss_zero (h : varianceLoss S = 0) : s S = m S := by
  by_contra hn
  have hs := Real.log_lt_sub_one_of_pos (div_pos (s_pos S) (m_pos S))
    (fun h => hn ((div_eq_one_iff_eq (m_pos S).ne').mp h))
  have hd := Real.log_le_sub_one_of_pos (div_pos (d_pos S) (mul_pos (by norm_num : (0:ℝ)<3) (m_pos S)))
  have ht : d S/(3*m S)-1+1/3*(s S/m S-1) = 0 := by
    field_simp [(m_pos S).ne']
    linarith [sum_sd S]
  unfold varianceLoss at h
  linarith

end Shape

open Shape

theorem gaussian_decomposition (G : NondegenerateGaussianPair) :
    let S := G.covariance
    2*gaussianScore G = varianceLoss S + (beta-5/3)*Real.log (A S)
      + 2/3*(Real.log (A S)-Real.log (B S)) := by
  let S := G.covariance
  have hx : S.variance 0 1 = S.x := by simp [Covariance.variance]
  have hy : S.variance 1 0 = S.y := by simp [Covariance.variance]
  unfold gaussianScore score
  rw [nondegenerate_joint_entropy,nondegenerate_projection_entropy G (by norm_num : (-1:ℝ) ≠ 0 ∨ (1:ℝ) ≠ 0),
    nondegenerate_projection_entropy G (by norm_num : (1:ℝ) ≠ 0 ∨ (1:ℝ) ≠ 0),
    nondegenerate_projection_entropy G (by norm_num : (0:ℝ) ≠ 0 ∨ (1:ℝ) ≠ 0),
    nondegenerate_projection_entropy G (by norm_num : (1:ℝ) ≠ 0 ∨ (0:ℝ) ≠ 0)]
  change _ = varianceLoss S + (beta-5/3)*Real.log (A S) + 2/3*(Real.log (A S)-Real.log (B S))
  rw [hx,hy]
  unfold varianceLoss A B
  have hdet : 0 < S.det := S.det_pos
  rw [Real.log_div (d_pos S).ne' (mul_pos (by norm_num : (0:ℝ)<3) (m_pos S)).ne',
    Real.log_mul (by norm_num : (3:ℝ)≠0) (m_pos S).ne',
    Real.log_div (s_pos S).ne' (m_pos S).ne',
    Real.log_div (mul_pos (by norm_num : (0:ℝ)<4) hdet).ne'
      (mul_pos (s_pos S) (d_pos S)).ne',
    Real.log_mul (by norm_num : (4:ℝ)≠0) hdet.ne',
    Real.log_mul (s_pos S).ne' (d_pos S).ne',
    Real.log_div (mul_pos S.x_pos S.y_pos).ne' (sq_pos_of_pos (m_pos S)).ne',
    Real.log_mul S.x_pos.ne' S.y_pos.ne',Real.log_pow]
  dsimp only [d,s,S]
  linarith only [beta_identity]

/-- The negative log terms give a quantitative bound even for very eccentric shapes. -/
theorem gaussian_stability (G : NondegenerateGaussianPair) :
    2*gaussianScore G ≤ varianceLoss G.covariance +
      (beta-5/3)*Real.log (A G.covariance) := by
  rw [gaussian_decomposition]
  have h := Real.log_le_log (A_pos G.covariance) (A_le_B G.covariance)
  linarith

theorem gaussian_endpoint (G : NondegenerateGaussianPair) : gaussianScore G ≤ 0 := by
  have hA := Real.log_nonpos (A_pos G.covariance).le (A_le_one G.covariance)
  have hc := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr beta_bounds.1.le) hA
  linarith [gaussian_stability G,varianceLoss_nonpos G.covariance]

theorem gaussian_endpoint_eq (G : NondegenerateGaussianPair) :
    gaussianScore G = 0 ↔ G.covariance.x = G.covariance.y ∧
      G.covariance.z = -G.covariance.x/2 := by
  let S := G.covariance
  have hst := gaussian_stability G
  have hv := varianceLoss_nonpos S
  have ha := Real.log_nonpos (A_pos S).le (A_le_one S)
  have hc := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr beta_bounds.1.le) ha
  constructor
  · intro hz
    change 2*gaussianScore G ≤ varianceLoss S + (beta-5/3)*Real.log (A S) at hst
    have h1 := varianceLoss_zero S (by linarith)
    have h2 : A S = 1 := by
      apply Real.log_injOn_pos (A_pos S) (show (0:ℝ)<1 by norm_num)
      rw [Real.log_one]
      nlinarith [beta_bounds.1]
    have he := (div_eq_one_iff_eq (mul_pos (s_pos S) (d_pos S)).ne').mp h2
    simp only [s,d,m,Covariance.variance,Covariance.det] at he h1
    have hxy : S.x = S.y := by nlinarith [sq_nonneg (S.x-S.y)]
    exact ⟨hxy,by change S.z = -S.x/2; linarith⟩
  · rintro ⟨hxy,hz⟩
    change S.x = S.y at hxy
    change S.z = -S.x/2 at hz
    have hs : s S = S.x := by unfold s Covariance.variance; rw [← hxy,hz]; ring
    have hd : d S = 3*S.x := by unfold d Covariance.variance; rw [← hxy,hz]; ring
    have hm : m S = S.x := by unfold m; rw [← hxy]; ring
    have hdet : S.det = 3/4*S.x^2 := by unfold Covariance.det; rw [← hxy,hz]; ring
    have h := gaussian_decomposition G
    change 2*gaussianScore G = varianceLoss S + (beta-5/3)*Real.log (A S) +
        2/3*(Real.log (A S)-Real.log (B S)) at h
    unfold varianceLoss A B at h
    rw [hs,hd,hm,hdet,← hxy] at h
    have hx := S.x_pos.ne'
    have hA : 4*(3/4*S.x^2)/(S.x*(3*S.x)) = 1 := by field_simp [hx]
    have hB : S.x*S.x/S.x^2 = 1 := by field_simp [hx]
    rw [hA,hB,div_self hx,div_self (mul_ne_zero (by norm_num) hx)] at h
    simp at h
    exact h

end SumDifference.Endpoint
