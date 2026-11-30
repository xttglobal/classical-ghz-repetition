/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZLinearHash
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! A reciprocal-occupancy estimate for the GHZ hash selection, and the
integer comparison in the 277-copy separation. -/
open scoped BigOperators
namespace SumDifference.GHZBall
open GHZLinearHash

/-- The contribution of all competing row words, counted over the complete
seed space. Here the competitors have already been restricted to the chosen
input parity. -/
theorem total_hash_competitors {n p : ℕ} [Fact p.Prime] (x : Word n)
    (competitors : Finset (Word n))
    (sep : ∀ y ∈ competitors, ∃ j, (y j : ZMod p) ≠ (x j : ZMod p)) :
    (∑ c : Fin n → ZMod p,
      (competitors.filter (fun y => hash c y = hash c x)).card) * p =
      competitors.card * Fintype.card (Fin n → ZMod p) := by
  classical
  have eqc (c : Fin n → ZMod p) :
      (competitors.filter (fun y => hash c y = hash c x)).card =
      ∑ y ∈ competitors, if hash c y = hash c x then 1 else 0 := by simp
  simp_rw [eqc]
  rw [Finset.sum_comm, Finset.sum_mul]
  calc
    _ = ∑ _y ∈ competitors, Fintype.card (Fin n → ZMod p) := by
      apply Finset.sum_congr rfl
      intro y hy
      simpa using collision_count (sep y hy)
    _ = _ := by simp

/-- One half maximizes the seed-to-fiber ratio factor. -/
theorem hash_factor_optimal {t : ℝ} (ht : 0 ≤ t) : t/(1+t)^3 ≤ 4/27 := by
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
  nlinarith only [mul_nonneg (sq_nonneg (2*t-1)) (by linarith : 0 ≤ t+4)]



private theorem amgm_inverse {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 ≤ a + b + c + (a*b*c)⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (mul_pos ha hb) hc))
  rw [Real.log_inv, Real.log_mul (mul_pos ha hb).ne' hc.ne',
    Real.log_mul ha.ne' hb.ne'] at h
  linarith [Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hb,
    Real.log_le_sub_one_of_pos hc]

private theorem tangent {a b c m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hm : 0 < m) :
    4*m ≤ (a+b+c) + m^4 * (a*b*c)⁻¹ := by
  have h := amgm_inverse (div_pos ha hm) (div_pos hb hm) (div_pos hc hm)
  calc
    4*m ≤ (a/m + b/m + c/m + (a/m*(b/m)*(c/m))⁻¹) * m :=
      mul_le_mul_of_nonneg_right h hm.le
    _ = _ := by field_simp [ha.ne', hb.ne', hc.ne', hm.ne']

/-- Three arbitrary correlated positive bucket sizes, indexed by uniformly
weighted seeds. A bound on the sum of their mean sizes gives a lower
bound on the mean probability of independently selecting the three words. -/
theorem reciprocal_bucket_survival {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) {m : ℝ} (hm : 0 < m)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hmean : ∑ i, (a i+b i+c i) ≤ (Fintype.card ι : ℝ)*(3*m)) :
    (Fintype.card ι : ℝ)/m^3 ≤ ∑ i, (a i*b i*c i)⁻¹ := by
  classical
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => tangent (ha i) (hb i) (hc i) hm)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  apply (div_le_iff₀ (pow_pos hm 3)).2
  apply (mul_le_mul_iff_left₀ hm).1
  nlinarith only [h, hmean]

/-- Per-triple survival including the two random offset choices. Each row
specifies the words other than the distinguished word that could occupy its
parity bucket. The cap K here counts competitors only. -/
theorem hash_survival {n p K : ℕ} [Fact p.Prime] (x : Fin 3 → Word n)
    (S : Fin 3 → Finset (Word n)) (size : ∀ i, (S i).card ≤ K)
    (sep : ∀ i y, y ∈ S i → ∃ j, (y j : ZMod p) ≠ (x i j : ZMod p)) :
    let L (i : Fin 3) (c : Fin n → ZMod p) : ℝ :=
      1 + (((S i).filter (fun y => hash c y = hash c (x i))).card : ℕ)
    (Fintype.card (Fin n → ZMod p) : ℝ)*(p/(p+K:ℝ)^3) ≤
      (∑ c, (L 0 c * L 1 c * L 2 c)⁻¹)/(p:ℝ)^2 := by
  classical
  intro L
  let N : ℝ := Fintype.card (Fin n → ZMod p)
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let m : ℝ := 1+(K:ℝ)/p
  have hm : 0 < m := by dsimp [m]; positivity
  have nonnegN : 0 ≤ N := by dsimp [N]; positivity
  have mean (i : Fin 3) : ∑ c, L i c ≤ N*m := by
    have he : (∑ c : Fin n → ZMod p,
        (((S i).filter (fun y => hash c y = hash c (x i))).card : ℝ)) * p =
        ((S i).card : ℝ) * N := by
      dsimp [N]
      exact_mod_cast total_hash_competitors (x i) (S i) (sep i)
    have hle : ((S i).card : ℝ) * N ≤ (K:ℝ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast size i) nonnegN
    have hs := (le_div_iff₀ hp).2 (he.le.trans hle)
    dsimp [L, m]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change N + _ ≤ _
    exact (add_le_add_right hs N).trans_eq (by ring)
  have hmean : ∑ c, (L 0 c+L 1 c+L 2 c) ≤ N*(3*m) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [mean 0, mean 1, mean 2]
  have posL (i c) : 0 < L i c := by dsimp [L]; positivity
  have hs := reciprocal_bucket_survival (L 0) (L 1) (L 2) hm (posL 0) (posL 1) (posL 2) hmean
  apply (le_div_iff₀ (pow_pos hp 2)).2
  refine le_trans (le_of_eq ?_) hs
  dsimp [m]
  field_simp [hp.ne']


/-- The first four terms of the binomial-tail numerator at 277 copies. -/
def firstFour : ℕ :=
  Nat.choose 277 139*3^138 + Nat.choose 277 140*3^137 +
  Nat.choose 277 141*3^136 + Nat.choose 277 142*3^135

set_option maxRecDepth 10000 in
theorem four_terms_certificate : 9*341422^277 < 4*firstFour*100000^277 := by
  unfold firstFour
  simp only [Nat.choose_eq_factorial_div_factorial (by decide : 139 ≤ 277),
    Nat.choose_eq_factorial_div_factorial (by decide : 140 ≤ 277),
    Nat.choose_eq_factorial_div_factorial (by decide : 141 ≤ 277),
    Nat.choose_eq_factorial_div_factorial (by decide : 142 ≤ 277)]
  decide +kernel

theorem four_terms_separate :
    (2 + Real.sqrt 2)^277 < (4:ℝ)*firstFour/9 := by
  have hs : Real.sqrt 2 < (141422:ℝ)/100000 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hr : 2 + Real.sqrt 2 < (341422:ℝ)/100000 := by linarith
  have hp := pow_lt_pow_left₀ hr (by positivity : 0 ≤ 2 + Real.sqrt 2)
    (by decide : 277 ≠ 0)
  refine hp.trans ?_
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h : (9:ℝ)*341422^277 < 4*(firstFour:ℝ)*100000^277 := by
    exact_mod_cast four_terms_certificate
  simpa only [mul_comm (9:ℝ) _] using h

end SumDifference.GHZBall
