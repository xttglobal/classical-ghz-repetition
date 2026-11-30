/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointGHZ
import Mathlib.Analysis.Subadditive

noncomputable section
open scoped Classical Topology
open Filter Finset
namespace SumDifference.GHZRate
open EndpointGHZ

private instance (n : ℕ) : Fintype (Strategy n) := Fintype.ofEquiv
  ((Bits n → Bits n) × (Bits n → Bits n) × (Bits n → Bits n))
  ⟨fun z => ⟨z.1,z.2.1,z.2.2⟩,fun t => (t.f,t.g,t.h),by rintro ⟨_,_,_⟩; rfl,by rintro ⟨_,_,_⟩; rfl⟩
private instance (n : ℕ) : Nonempty (Strategy n) := ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0⟩⟩

def W (n : ℕ) : ℕ := univ.sup (fun t : Strategy n => (wins t).card)
theorem card_le_W {n} (t : Strategy n) : (wins t).card ≤ W n :=
  Finset.le_sup (f := fun t => (wins t).card) (mem_univ t)
theorem attained (n : ℕ) : ∃ t : Strategy n, (wins t).card=W n := by
  obtain ⟨t,_,h⟩ := (univ : Finset (Strategy n)).exists_max_image (fun t => (wins t).card) univ_nonempty
  exact ⟨t,le_antisymm (card_le_W _) (Finset.sup_le h)⟩
theorem W_pos (n : ℕ) : 0<W n := by
  let t : Strategy n := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩
  have h : (0,0) ∈ wins t := by simp [wins,t]
  exact lt_of_lt_of_le (card_pos.mpr ⟨_,h⟩) (card_le_W _)
theorem W_le (n : ℕ) : W n ≤ 4^n := by
  obtain ⟨t,h⟩ := attained n
  rw [←h]
  simpa [Bits,← mul_pow] using (card_le_univ (wins t))

private def join {n m} (f : Bits n → Bits n) (g : Bits m → Bits m) (z : Bits (n+m)) :=
  Fin.append (f (fun i => z (Fin.castAdd m i))) (g (fun i => z (Fin.natAdd n i)))

private theorem join_append {n m} (f : Bits n → Bits n) (g : Bits m → Bits m) (x : Bits n) (y : Bits m) :
    join f g (Fin.append x y)=Fin.append (f x) (g y) := by simp [join,Fin.append_left,Fin.append_right]

private theorem append_op {n m} (op : ZMod 2 → ZMod 2 → ZMod 2) (x z : Bits n) (y v : Bits m) :
    (fun i => op (Fin.append x y i) (Fin.append z v i)) =
      Fin.append (fun i => op (x i) (z i)) (fun i => op (y i) (v i)) := by
  funext i
  exact Fin.addCases (fun j => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) i

theorem W_super (n m : ℕ) : W n*W m≤W (n+m) := by
  obtain ⟨p,hp⟩ := attained n
  obtain ⟨r,hr⟩ := attained m
  rw [←hp,←hr]
  let t : Strategy (n+m) := ⟨join p.f r.f,join p.g r.g,join p.h r.h⟩
  let pairs (a : (Bits n×Bits n)×(Bits m×Bits m)) :=
    (Fin.append a.1.1 a.2.1,Fin.append a.1.2 a.2.2)
  have inj : Function.Injective pairs := by
    intro a b he
    have h0 := congrArg Prod.fst he
    have h1 := congrArg Prod.snd he
    apply Prod.ext <;> apply Prod.ext <;> funext i
    · simpa [pairs,Fin.append_left] using congrFun h0 (Fin.castAdd m i)
    · simpa [pairs,Fin.append_left] using congrFun h1 (Fin.castAdd m i)
    · simpa [pairs,Fin.append_right] using congrFun h0 (Fin.natAdd n i)
    · simpa [pairs,Fin.append_right] using congrFun h1 (Fin.natAdd n i)
  rw [← card_product,← card_image_of_injective _ inj]
  apply (card_le_card ?_).trans (card_le_W t)
  intro z hz
  obtain ⟨⟨⟨x,y⟩,⟨x',y'⟩⟩,hm,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,hw'⟩ := mem_product.mp hm
  have eq := (mem_filter.mp hw).2
  have eq' := (mem_filter.mp hw').2
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  change join p.f r.f (Fin.append x x')+join p.g r.g (Fin.append y y')+
    join p.h r.h (Fin.append x x'+Fin.append y y')=Fin.append x x'*Fin.append y y'
  have add (a c : Bits n) (b d : Bits m) :
      Fin.append a b+Fin.append c d=Fin.append (a+c) (b+d) := append_op (·+·) ..
  have mul (a c : Bits n) (b d : Bits m) :
      Fin.append a b*Fin.append c d=Fin.append (a*c) (b*d) := append_op (·*·) ..
  rw [add,join_append,join_append,join_append,add,add,mul,eq,eq']

private theorem sub : Subadditive (fun n => -Real.log (W n)) := by
  intro n m
  have h := Real.log_le_log (by exact_mod_cast Nat.mul_pos (W_pos n) (W_pos m))
    (show ((W n*W m:ℕ):ℝ)≤W (n+m) by exact_mod_cast W_super n m)
  rw [Nat.cast_mul,Real.log_mul (by positivity [W_pos n]) (by positivity [W_pos m])] at h
  linarith
private theorem bounded : BddBelow (Set.range fun n : ℕ => -Real.log (W n)/(n:ℝ)) := by
  refine ⟨-Real.log 4,?_⟩
  rintro _ ⟨n,rfl⟩
  cases n with
  | zero => simp [Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  | succ n =>
    apply (le_div_iff₀ (by positivity)).mpr
    have h := Real.log_le_log (show 0<(W (n+1):ℝ) by exact_mod_cast W_pos _)
      (show (W (n+1):ℝ)≤4^(n+1) by exact_mod_cast W_le (n+1))
    rw [Real.log_pow] at h
    linarith

/-- Natural logarithm of the number of wins per coordinate, in the limit. -/
def logGrowth := -sub.lim
/-- Limiting classical win probability per coordinate. -/
def rho := Real.exp logGrowth/4

theorem log_four_mul_rho : Real.log (4*rho)=logGrowth := by
  rw [show 4*rho=Real.exp logGrowth by unfold rho; ring,Real.log_exp]

theorem growth_limit : Tendsto (fun n : ℕ => Real.log (W n)/(n:ℝ)) atTop (𝓝 logGrowth) := by
  apply (sub.tendsto_lim bounded).neg.congr'
  filter_upwards [] with n
  ring
theorem growth_bound {n : ℕ} (hn : n≠0) : Real.log (W n)/(n:ℝ) ≤ logGrowth := by
  have h := sub.lim_le_div bounded hn
  simpa [logGrowth,neg_div] using neg_le_neg h

/-- The rate is the limit of the usual nth roots of the optimal win probabilities. -/
theorem rho_limit : Tendsto (fun n : ℕ => ((W n:ℝ)/4^n)^(1/(n:ℝ))) atTop (𝓝 rho) := by
  apply ((Real.continuous_exp.continuousAt.tendsto.comp growth_limit).div_const 4).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have wp : 0<(W n:ℝ) := by exact_mod_cast W_pos n
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by positivity),Real.log_div wp.ne' (by positivity),Real.log_pow,
    ← Real.exp_log (by norm_num : (0:ℝ)<4),← Real.exp_sub]
  congr 1
  rw [Real.log_exp]
  field_simp

end SumDifference.GHZRate
