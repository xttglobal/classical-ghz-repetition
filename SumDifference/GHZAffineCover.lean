/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZGaussianRate
import Mathlib.Analysis.Real.Sqrt

/-! The value with an affine-covered response in repeated classical GHZ.
The Fourier argument uses only finite sums over the binary cube. -/
noncomputable section
open scoped Classical
open Finset
namespace SumDifference.GHZAffineCover
open EndpointGHZ

private def sign (a : ZMod 2) : ℝ := if a=0 then 1 else -1

private theorem bit_sum (f : ZMod 2 → ℝ) : ∑ i, f i = f 0+f 1 := Fin.sum_univ_two f

private theorem bits : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide

private theorem sign_add (a b : ZMod 2) : sign (a+b)=sign a*sign b := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;> simp only [show (1+1 : ZMod 2)=0 by decide,zero_add,add_zero,sign,if_neg (one_ne_zero : (1:ZMod 2)≠0)] <;> norm_num

def phase {n} (x : Bits n) : ℝ := ∏ i,sign (x i)

theorem phase_add {n} (x y : Bits n) : phase (x+y)=phase x*phase y := by
  simp [phase,sign_add,Finset.prod_mul_distrib]

theorem phase_sq {n} (x : Bits n) : phase x ^ 2=1 := by
  have f (a : ZMod 2) : sign a ^ 2 = 1 := by unfold sign; split_ifs <;> norm_num
  simp [phase,←Finset.prod_pow, f]

theorem phase_eq_of_sum_eq {n m : ℕ} {x : Bits n} {y : Bits m}
    (h : (∑ i, x i) = ∑ i, y i) : phase x = phase y := by
  classical
  have hprod {k : ℕ} (u : Bits k) (s : Finset (Fin k)) :
      sign (∑ i ∈ s, u i) = ∏ i ∈ s, sign (u i) := by
    induction s using Finset.induction_on with
    | empty => simp [sign]
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]
  exact (hprod x univ).symm.trans ((congrArg sign h).trans (hprod y univ))

private theorem bit_orth (a : ZMod 2) : ∑ i,sign (i*a) = if a=0 then 2 else 0 := by
  rcases bits a with rfl|rfl <;> norm_num [bit_sum, sign]

theorem cube_orth {n} (a : Bits n) :
    ∑ x : Bits n,phase (x*a) = if a=0 then (2:ℝ)^n else 0 := by
  change (∑ x : Bits n, ∏ i, sign (x i*a i)) = _
  rw [← Fintype.prod_sum (fun i s => sign (s*a i))]
  simp_rw [bit_orth]
  split_ifs with h
  · subst a; simp
  · obtain ⟨i,hi⟩ : ∃ i, a i≠0 := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private def fibreSize (a : ZMod 2) : ℝ := if a=0 then 2 else 1
private def factor (a : ZMod 2) : ℝ := if a=0 then 4 else 2*Real.sqrt 2

private theorem cube_collisions {n} (s y : Bits n) :
    ∑ z : Bits n,(if s*y=s*z then (1:ℝ) else 0) = ∏ i, fibreSize (s i) := by
  have eq (z : Bits n) : (if s*y=s*z then (1:ℝ) else 0) =
      ∏ i, (if s i*y i=s i*z i then (1:ℝ) else 0) := by
    split_ifs with he
    · have hi (i) : s i*y i = s i*z i := congrFun he i
      simp only [hi, if_true, Finset.prod_const_one]
    · obtain ⟨i,hi⟩ : ∃ i, s i*y i≠s i*z i := by
        by_contra! hp
        exact he (funext hp)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun i v => if s i*y i=s i*v then (1:ℝ) else 0)]
  apply Finset.prod_congr rfl
  intro i _
  have f (a b : ZMod 2) : (∑ z : ZMod 2,if a*b=a*z then (1:ℝ) else 0)=fibreSize a := by
    rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;> norm_num [bit_sum,fibreSize]
  exact f _ _

private theorem bit_cancel : ∀ a b : ZMod 2, a+b=0 ↔ a=b := by decide

theorem cube_cancel {n} (a b : Bits n) : a+b=0 ↔ a=b := by
  constructor
  · intro h; exact funext fun i => (bit_cancel _ _).mp (congrFun h i)
  · rintro rfl; exact funext fun i => (bit_cancel _ _).mpr rfl

private theorem orth_pair {n} (s y z : Bits n) :
    ∑ x, phase (x*(s*y))*phase (x*(s*z)) =
      if s*y=s*z then (2:ℝ)^n else 0 := by
  simp_rw [← phase_add,← mul_add]
  rw [cube_orth,mul_add]; simp only [cube_cancel]

private theorem phase_mul_le {n} (x y : Bits n) : phase x * phase y ≤ 1 := by
  nlinarith [phase_sq x, phase_sq y, sq_nonneg (phase x-phase y)]

private theorem energy {n} (s : Bits n) (B : Bits n → Bits n) :
    (∑ x : Bits n,(∑ y : Bits n,phase (s*B y)*phase (x*(s*y)))^2) ≤
      (2:ℝ)^(2*n) * ∏ i, fibreSize (s i) := by
  let t := fun (x y : Bits n) => phase (s*B y)*phase (x*(s*y))
  have expand (x : Bits n) : (∑ y,t x y)^2 =
      ∑ y, ∑ z, (phase (s*B y)*phase (s*B z))*(phase (x*(s*y))*phase (x*(s*z))) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _; dsimp [t]; ring
  change (∑ x,(∑ y,t x y)^2) ≤ _
  simp_rw [expand]
  rw [Finset.sum_comm]
  have inner (y : Bits n) : (∑ x : Bits n, ∑ z : Bits n, (phase (s*B y)*phase (s*B z))*
      (phase (x*(s*y))*phase (x*(s*z)))) ≤ (2:ℝ)^n * ∏ i, fibreSize (s i) := by
    rw [Finset.sum_comm,← cube_collisions s y,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    rw [← Finset.mul_sum,orth_pair]
    split_ifs
    · simpa only [mul_one,one_mul] using mul_le_mul_of_nonneg_right (phase_mul_le (s*B y) (s*B z)) (by positivity : 0≤(2:ℝ)^n)
    · simp
  have h := Finset.sum_le_sum (fun y (_ : y∈Finset.univ) => inner y)
  apply h.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_pi,ZMod.card,Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [two_mul,pow_add]
  exact le_of_eq (by ring)

private theorem moment {n} (s : Bits n) (A B : Bits n → Bits n) :
    ∑ x,∑ y, phase (s*(A x+B y+x*y)) ≤ ∏ i,factor (s i) := by
  have charform (x y : Bits n) : phase (s*(A x+B y+x*y)) =
      phase (s*A x)*(phase (s*B y)*phase (x*(s*y))) := by
    rw [mul_add,mul_add,phase_add,phase_add,show s*(x*y)=x*(s*y) by ring]
    ring
  simp_rw [charform,←Finset.mul_sum]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : Bits n => phase (s*A x))
    (fun x => ∑ y : Bits n, phase (s*B y)*phase (x*(s*y)))
  simp only [phase_sq,Finset.sum_const,Finset.card_univ,Fintype.card_pi,
    ZMod.card,Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,mul_one] at cs
  have ef := energy s B
  have sq (a : ZMod 2) : (factor a)^2 = 8*fibreSize a := by
    rcases bits a with rfl|rfl <;> norm_num [factor,fibreSize,mul_pow,Real.sq_sqrt]
  have fac : (∏ i, factor (s i))^2 = 8^n*∏ i,fibreSize (s i) := by
    rw [←Finset.prod_pow]; simp_rw [sq]; simp [Finset.prod_mul_distrib]
  have rhs : 0≤∏ i,factor (s i) := Finset.prod_nonneg fun i _ => by unfold factor; split_ifs <;> positivity
  have hpow : (2:ℝ)^n*2^(2*n)=8^n := by rw [pow_mul,← mul_pow]; norm_num
  have both := mul_le_mul_of_nonneg_left ef (by positivity : 0≤(2:ℝ)^n)
  rw [←mul_assoc,hpow,←fac] at both
  have hh := cs.trans (by simpa [Bits] using both)
  exact le_of_sq_le_sq hh rhs

/-- Repeated CHSH with unrestricted deterministic responses on the two sides. -/
def chsh {n} (A B : Bits n → Bits n) : Finset (Bits n × Bits n) :=
  univ.filter fun z => A z.1+B z.2=z.1*z.2

/-- The elementary Walsh bound in counting normalization. -/
theorem chsh_bound {n} (A B : Bits n → Bits n) :
    ((chsh A B).card:ℝ) ≤ (2+Real.sqrt 2)^n := by
  let E := fun x y : Bits n => A x + B y + x*y
  have expn (x y : Bits n) :
      (if A x+B y=x*y then (2:ℝ)^n else 0) = ∑ s : Bits n,phase (s*E x y) := by
    rw [cube_orth]; simp only [E,cube_cancel]
  have left : (2:ℝ)^n*(chsh A B).card =
      ∑ x : Bits n,∑ y : Bits n, if A x+B y=x*y then (2:ℝ)^n else 0 := by
    rw [← Fintype.sum_prod_type (fun z : Bits n × Bits n => if A z.1+B z.2=z.1*z.2 then (2:ℝ)^n else 0)]
    simp [chsh,←Finset.sum_filter,nsmul_eq_mul,mul_comm]
  have all := Finset.sum_le_sum fun s (_ : s∈Finset.univ) => moment s A B
  have ts : (2:ℝ)^n*(chsh A B).card ≤ ∑ s : Bits n,∏ i, factor (s i) := by
    rw [left]; simp_rw [expn]
    calc
      _ = ∑ x, ∑ s : Bits n, ∑ y, phase (s*E x y) := by
        apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
      _ ≤ _ := all
  rw [← Fintype.sum_pow,bit_sum] at ts
  have val : factor 0+factor 1=2*(2+Real.sqrt 2) := by norm_num [factor]; ring
  rw [val,mul_pow] at ts
  exact (mul_le_mul_iff_right₀ (by positivity : 0<(2:ℝ)^n)).mp ts

/-- Each queried response coincides with one of M arbitrary affine maps.
The covering domains need not be subspaces. -/
def Covered {n : ℕ} (f : Bits n → Bits n) (M : ℕ) : Prop :=
  ∃ (L : Fin M → (Bits n →+ Bits n)) (c : Fin M → Bits n),
    ∀ x, ∃ i, f x=L i x+c i

private theorem third_chsh {n} (t : Strategy n) (L : Bits n →+ Bits n) (c : Bits n)
    (x y : Bits n) (h : t.h (x+y)=L (x+y)+c) :
    (x,y)∈wins t ↔ (x,y)∈chsh (fun u => t.f u+L u+c) (fun u => t.g u+L u) := by
  simp only [wins,chsh,Finset.mem_filter,Finset.mem_univ,true_and,h,map_add]
  simp [add_comm,add_left_comm,add_assoc]

theorem third_is_chsh {n} (t : Strategy n) (L : Bits n →+ Bits n) (c : Bits n)
    (hh : t.h = fun u => L u+c) :
    wins t = chsh (fun u => t.f u+L u+c) (fun u => t.g u+L u) := by
  ext ⟨x,y⟩
  exact third_chsh t L c x y (congrFun hh _)

/-- Fixing an arbitrary affine response for the third player leaves exactly
the repeated CHSH winning sets as the other two responses vary. -/
theorem third_realizes_chsh {n} (L : Bits n →+ Bits n) (c : Bits n)
    (A B : Bits n → Bits n) :
    ∃ t : Strategy n, t.h=(fun u => L u+c) ∧ wins t=chsh A B := by
  let t : Strategy n := ⟨fun x => A x-(L x+c),fun y => B y-L y,fun u => L u+c⟩
  refine ⟨t,rfl,?_⟩
  ext z
  obtain ⟨x,y⟩ := z
  rw [third_chsh t L c x y rfl]
  simp [chsh,t]; abel_nf

private theorem third_bound {n M} (t : Strategy n) (cov : Covered t.h M) :
    ((wins t).card:ℝ) ≤ M*(2+Real.sqrt 2)^n := by
  obtain ⟨L,c,h⟩ := cov
  let sets := fun i => chsh (fun u => t.f u+L i u+c i) (fun u => t.g u+L i u)
  have sub : wins t ⊆ univ.biUnion sets := by
    rintro ⟨x,y⟩ hw
    obtain ⟨i,hi⟩ := h (x+y)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(third_chsh t (L i) (c i) x y hi).mp hw⟩
  calc
    _ ≤ ((∑ i, (sets i).card:ℕ):ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin M,(2+Real.sqrt 2)^n := by
      push_cast
      exact Finset.sum_le_sum (fun i _ => chsh_bound _ _)
    _ = _ := by simp [nsmul_eq_mul]

def swapX {n} (t : Strategy n) : Strategy n := ⟨t.h,fun y => t.g y+y,t.f⟩
def swapY {n} (t : Strategy n) : Strategy n := ⟨fun x => t.f x+x,t.h,t.g⟩

private theorem cube_square {n} (x : Bits n) : x*x=x := by
  funext i; exact (show ∀a:ZMod 2,a*a=a by decide) (x i)

private theorem add_self_cube {n} (x : Bits n) : x+x=0 := (cube_cancel ..).mpr rfl

theorem first_to_third {n} (t : Strategy n) : (wins t).card ≤ (wins (swapX t)).card := by
  apply Finset.card_le_card_of_injOn (fun z : Bits n × Bits n => (z.1+z.2,z.2))
  · rintro ⟨x,y⟩ hw
    have h := (Finset.mem_filter.mp hw).2
    change t.f x+t.g y+t.h (x+y)=x*y at h
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change t.h (x+y)+(t.g y+y)+t.f (x+y+y)=(x+y)*y
    rw [add_assoc x y y, add_self_cube,add_zero,add_mul,cube_square,←h]
    abel
  · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
    obtain ⟨hs,rfl⟩ := Prod.mk.inj he
    exact Prod.ext (add_right_cancel hs) rfl

theorem second_to_third {n} (t : Strategy n) : (wins t).card ≤ (wins (swapY t)).card := by
  apply Finset.card_le_card_of_injOn (fun z : Bits n × Bits n => (z.1,z.1+z.2))
  · rintro ⟨x,y⟩ hw
    have h := (Finset.mem_filter.mp hw).2
    change t.f x+t.g y+t.h (x+y)=x*y at h
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (t.f x+x)+t.h (x+y)+t.g (x+(x+y))=x*(x+y)
    rw [←add_assoc x x y,add_self_cube,zero_add,mul_add,cube_square,←h]
    abel
  · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
    obtain ⟨rfl,hs⟩ := Prod.mk.inj he
    exact Prod.ext rfl (add_left_cancel hs)

/-- The other two responses are arbitrary. -/
theorem affineCover_wins {n M} (t : Strategy n)
    (h : Covered t.f M ∨ Covered t.g M ∨ Covered t.h M) :
    ((wins t).card:ℝ) ≤ M*(2+Real.sqrt 2)^n := by
  rcases h with h|h|h
  · exact (by exact_mod_cast first_to_third t :
        ((wins t).card:ℝ) ≤ (wins (swapX t)).card).trans (third_bound _ h)
  · exact (by exact_mod_cast second_to_third t :
        ((wins t).card:ℝ) ≤ (wins (swapY t)).card).trans (third_bound _ h)
  · exact third_bound _ h

def base : ℝ := (2+Real.sqrt 2)/4

theorem base_lt_gaussian : base < Real.sqrt 3/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h' := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold base
  nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, sq_nonneg (Real.sqrt 2-3/2),
    mul_self_lt_mul_self_iff (show 0≤2+Real.sqrt 2 by positivity) (show 0≤2*Real.sqrt 3 by positivity)]

theorem affineCover_probability {n M} (t : Strategy n)
    (h : Covered t.f M ∨ Covered t.g M ∨ Covered t.h M) :
    ((wins t).card:ℝ)/4^n ≤ M*base^n := by
  unfold base
  rw [div_pow, ←mul_div_assoc]
  exact div_le_div_of_nonneg_right (affineCover_wins t h) (by positivity)

theorem affineCover_lower {n M} (t : Strategy n) (r : ℝ)
    (h : Covered t.f M ∨ Covered t.g M ∨ Covered t.h M)
    (hw : r^n ≤ ((wins t).card:ℝ)/4^n) : (r/base)^n ≤ M := by
  rw [div_pow]
  exact (div_le_iff₀ (by unfold base; positivity)).mpr (hw.trans (affineCover_probability t h))

/-- Optimal play requires exponentially many affine pieces for each player's
response. The conclusion is eventually valid for every strict lower rate. -/
theorem optimal_exponential_covers (t : (n : ℕ) → Strategy n) (M : ℕ → ℕ)
    (opt : ∀ n, (wins (t n)).card = GHZRate.W n)
    (cov : ∀ n, Covered (t n).f (M n) ∨ Covered (t n).g (M n) ∨ Covered (t n).h (M n))
    {r : ℝ} (hr : 0 ≤ r) (hlim : r < Real.sqrt 3/2) :
    ∀ᶠ n in Filter.atTop, (r/base)^n ≤ M n := by
  have ev := (tendsto_order.mp GHZRate.rho_limit).1 r
    (hlim.trans_le GHZGaussianRate.sqrt_three_div_two_le_rho)
  filter_upwards [ev,Filter.eventually_gt_atTop 0] with n hn hp
  apply affineCover_lower _ _ (cov n)
  rw [opt]
  have hpow := pow_le_pow_left₀ hr hn.le n
  simpa only [one_div,Real.rpow_inv_natCast_pow (by positivity : 0 ≤ (GHZRate.W n : ℝ)/4^n)
    (by omega : n≠0)] using hpow

end SumDifference.GHZAffineCover
