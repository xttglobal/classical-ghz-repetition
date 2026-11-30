/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.HomogenizationCore
import Foundations.Entropy.ProjectiveSlopes

noncomputable section
open scoped BigOperators Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.Homogenization

def BalancedAdmissible (R : Finset Slope) (s : Slope) (β : ℝ) : Prop :=
  ∀ p : FiniteLaw (ℚ × ℚ),
    (β-1)*entropy p+(2-β)*projEntropy p s ≤ β*maxInputEntropy R p

theorem ordinary_implies_balanced_finite_slopes (R : Finset ℚ)
    (hR : ValidSlopeSystem (R.image (fun r : ℚ => (r : Slope))) ⊤)
    (β : ℝ) (hb : OrdinaryAdmissible (R.image (fun r : ℚ => (r : Slope))) ⊤ β) :
    BalancedAdmissible (R.image (fun r : ℚ => (r : Slope))) ⊤ β := by
  intro law
  have h := ordinary_implies_homogeneous_finite_slopes R hR β hb law
  have hj := chain_rule law
  change (β-1)*entropy law+(2-β)*entropy (FiniteLaw.snd law) ≤ _
  rw [hj]
  nlinarith

theorem ordinary_implies_balanced_top (R : Finset Slope) (hR : ValidSlopeSystem R ⊤)
    (β : ℝ) (hb : OrdinaryAdmissible R ⊤ β) : BalancedAdmissible R ⊤ β := by
  let Rq := R.image (fun r : Slope => r.untopD 0)
  have heq : Rq.image (fun r : ℚ => (r : Slope)) = R := by
    dsimp only [Rq]
    rw [Finset.image_image]
    calc
      _ = R.image (fun r : Slope => r) := by
        apply Finset.image_congr
        intro r hr
        have hrtop : r ≠ ⊤ := fun he => hR.2 (he ▸ hr)
        obtain ⟨q,rfl⟩ := WithTop.ne_top_iff_exists.mp hrtop
        simp only [Function.comp_apply,WithTop.untopD_coe]
      _ = R := Finset.image_id
  have hRq : ValidSlopeSystem (Rq.image (fun r : ℚ => (r : Slope))) ⊤ := by rw [heq]; exact hR
  have hβq : OrdinaryAdmissible (Rq.image (fun r : ℚ => (r : Slope))) ⊤ β := by rw [heq]; exact hb
  have h := ordinary_implies_balanced_finite_slopes Rq hRq β hβq
  simpa only [heq] using h

theorem balancedAdmissible_covariance (A : RationalGL2) (R : Finset Slope) (s : Slope) (β : ℝ) :
    BalancedAdmissible R s β ↔ BalancedAdmissible (R.image A.slope) (A.slope s) β := by
  constructor
  · intro h p
    have hp := h (FiniteLaw.map A.pair p)
    simpa only [A.entropy_map_pair,A.projEntropy_map_pair,A.maxInputEntropy_map_pair] using hp
  · intro h p
    obtain ⟨q,rfl⟩ := A.map_pair_bijective.2 p
    simpa only [A.entropy_map_pair,A.projEntropy_map_pair,A.maxInputEntropy_map_pair] using h q

theorem exists_projective_output_top (s : Slope) : ∃ A : RationalGL2, A.slope s = ⊤ := by
  induction s using WithTop.recTopCoe with
  | top => exact ⟨1,by simp⟩
  | coe q =>
    refine ⟨⟨-q,1,1,0,by norm_num⟩,?_⟩
    simp [RationalGL2.slope,RationalGL2.row,rowSlope,slopeRow]

theorem ordinary_implies_balanced (R : Finset Slope) (s : Slope) (hR : ValidSlopeSystem R s)
    (β : ℝ) (hb : OrdinaryAdmissible R s β) : BalancedAdmissible R s β := by
  obtain ⟨A,hA⟩ := exists_projective_output_top s
  apply (balancedAdmissible_covariance A R s β).mpr
  have hβ := (A.ordinaryAdmissible_covariance R s β).mp hb
  have hvalid := A.valid_image_slopes R s hR
  rw [hA] at hβ hvalid ⊢
  exact ordinary_implies_balanced_top (R.image A.slope) hvalid β hβ

theorem balancedAdmissible_ge_one (R : Finset Slope) (s : Slope) (hR : 2 ≤ R.card)
    (β : ℝ) (hb : BalancedAdmissible R s β) : 1 ≤ β := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : Real.log 2 ≤ β*Real.log 2 := by
    induction s using WithTop.recTopCoe with
    | top =>
      have h := hb (axisLaw true)
      rw [entropy_axisLaw,projEntropy_axis_vertical_top,maxInputEntropy_axis R hR true] at h
      nlinarith
    | coe r =>
      have h := hb (axisLaw false)
      rw [entropy_axisLaw,projEntropy_axis_horizontal,maxInputEntropy_axis R hR false] at h
      nlinarith
  apply (mul_le_mul_iff_of_pos_right hlog).mp
  simpa only [one_mul] using hbound

theorem balanced_implies_ordinary (R : Finset Slope) (s : Slope) (hR : 2 ≤ R.card)
    (β : ℝ) (hb : BalancedAdmissible R s β) : OrdinaryAdmissible R s β := by
  have hβ := balancedAdmissible_ge_one R s hR β hb
  intro law
  have h := hb law
  have hproj : projEntropy law s ≤ entropy law := entropy_map_le (projection s) law
  have hmul := mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hproj)
  nlinarith

theorem ordinaryAdmissible_iff_balanced (R : Finset Slope) (s : Slope)
    (hR : ValidSlopeSystem R s) (β : ℝ) :
    OrdinaryAdmissible R s β ↔ BalancedAdmissible R s β :=
  ⟨ordinary_implies_balanced R s hR β,balanced_implies_ordinary R s hR.1 β⟩

theorem SD_balanced_admissible (R : Finset Slope) (s : Slope) (hR : ValidSlopeSystem R s) :
    BalancedAdmissible R s (SD R s hR) :=
  ordinary_implies_balanced R s hR (SD R s hR) (SD_ordinaryAdmissible R s hR)

end SumDifference.Homogenization
