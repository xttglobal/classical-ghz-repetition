/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointAbelianTransfer

/-! A winning transcript of the repeated classical GHZ game gives an
injective restricted difference in a quaternary vector group. -/
noncomputable section
open scoped Classical
open Foundations.Entropy Foundations.Entropy.RationalGL2
namespace SumDifference.EndpointGHZ
open Endpoint

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Quads (n : ℕ) := Fin n → ZMod 4

def digit (x u : ZMod 2) : ZMod 4 := ((x.val + 2*u.val : ℕ) : ZMod 4)
def lift {n} (x u : Bits n) : Quads n := fun i => digit (x i) (u i)
def low {n} (v : Quads n) : Bits n := fun i => ((v i).val : ZMod 2)

structure Strategy (n : ℕ) where
  f : Bits n → Bits n
  g : Bits n → Bits n
  h : Bits n → Bits n

/-- The AND predicate is equivalent to the GHZ OR predicate by adding the
third question to its answer, since x OR y = (x XOR y) XOR (x AND y). -/
def wins {n} (t : Strategy n) : Finset (Bits n × Bits n) :=
  Finset.univ.filter fun z => t.f z.1+t.g z.2+t.h (z.1+z.2) = z.1*z.2

private theorem sum_digit : ∀ x y u v w : ZMod 2, u+v+w=x*y →
    digit x u+digit y v=digit (x+y) w := by decide
private theorem low_diff : ∀ x y u v : ZMod 2,
    (((digit x u-digit y v).val : ℕ) : ZMod 2) = x+y := by decide
private theorem double_inj : ∀ x y u v : ZMod 2,
    digit x u+digit x u = digit y v+digit y v → x=y := by decide

def coded {n} (t : Strategy n) (z : Bits n × Bits n) : Quads n × Quads n :=
  (lift z.1 (t.f z.1),lift z.2 (t.g z.2))

theorem coded_sum {n} (t : Strategy n) {z} (hz : z ∈ wins t) :
    (coded t z).1+(coded t z).2 = lift (z.1+z.2) (t.h (z.1+z.2)) := by
  have h := (Finset.mem_filter.mp hz).2
  funext i
  exact sum_digit _ _ _ _ _ (congrFun h i)

theorem coded_diff_inj {n} (t : Strategy n) :
    Set.InjOn (fun z => (coded t z).1-(coded t z).2) (wins t : Set _) := by
  intro x hx y hy he
  have lo (z : Bits n × Bits n) :
      low ((coded t z).1-(coded t z).2) = z.1+z.2 := by
    funext i; exact low_diff _ _ _ _
  have hs := congrArg low he
  rw [lo,lo] at hs
  have eqs := (coded_sum t hx).trans (by rw [hs,← coded_sum t hy])
  have hdouble := congrArg₂ (·+·) he eqs
  have dbl (a b : Quads n) : (a-b)+(a+b)=a+a := by abel
  rw [dbl,dbl] at hdouble
  have hx0 : x.1=y.1 := funext fun i => double_inj _ _ _ _ (congrFun hdouble i)
  rw [hx0] at hs
  exact Prod.ext hx0 (add_left_cancel hs)

/-- Any winning-set cardinality above the Gaussian threshold strictly
increases the ordinary classical exponent. -/
theorem violation_improves_classical {n} (t : Strategy n)
    (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope))
    (h : ((2^n : ℕ):ℝ)^beta < ((wins t).card:ℝ)) :
    beta < SD standardInputs ((-1:ℚ):Slope) valid := by
  letI : DecidableEq (Quads n) := Classical.decEq _
  letI : DecidableEq (Quads n × Quads n) := Classical.decEq _
  let P := (wins t).image (coded t)
  have bound (f : Quads n × Quads n → Quads n) (g : Bits n × Bits n → Bits n)
      (u : Bits n → Quads n) (he : ∀ z ∈ wins t, f (coded t z) = u (g z)) :
      (P.image f).card ≤ 2^n := by
    have sub : P.image f ⊆ Finset.univ.image u := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨g y,Finset.mem_univ _,(he y hy).symm⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [Bits]))
  have hd : (P.image (fun z => z.1-z.2)).card = (wins t).card := by
    unfold P
    rw [Finset.image_image]
    exact Finset.card_image_of_injOn (coded_diff_inj t)
  apply EndpointAbelianTransfer.graph_violation_improves_classical valid P (2^n)
    (bound Prod.fst Prod.fst (fun x => lift x (t.f x)) (fun _ _ => rfl))
    (bound Prod.snd Prod.snd (fun x => lift x (t.g x)) (fun _ _ => rfl))
    (bound (fun z => z.1+z.2) (fun z => z.1+z.2) (fun x => lift x (t.h x))
      (fun _ ha => coded_sum t ha))
  rwa [hd]

/-- The threshold can be checked in natural-number arithmetic. -/
theorem violation_of_squared_count {n} (t : Strategy n)
    (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope))
    (h : 12^n < (wins t).card^2) :
    beta < SD standardInputs ((-1:ℚ):Slope) valid := by
  apply violation_improves_classical t valid
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have key : Real.log 2 * beta * 2 = Real.log 12 := by
    change Real.log 2 * (Real.log 12 / Real.log 4) * 2 = Real.log 12
    rw [l4]; field_simp
  have square : (((2:ℝ)^n)^beta)^2 = (12:ℝ)^n := by
    rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,← Real.exp_nat_mul,
      ← Real.exp_log (by norm_num : (0:ℝ)<12),← Real.exp_nat_mul]
    congr 1
    linear_combination (n:ℝ)*key
  push_cast
  have hr : (12:ℝ)^n < ((wins t).card:ℝ)^2 := by exact_mod_cast h
  by_contra! hn
  have hq := pow_le_pow_left₀ (Nat.cast_nonneg (wins t).card) hn 2
  linarith

end SumDifference.EndpointGHZ
