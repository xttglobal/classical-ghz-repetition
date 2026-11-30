/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZBallLattice
import SumDifference.GHZBallRounding
import Mathlib.Data.Nat.Prime.Infinite

/-! Passage from the finite parity hashing theorem to normalized Euclidean ball volume. -/
noncomputable section
open scoped Topology Classical
open Filter MeasureTheory
namespace SumDifference.GHZBallTransfer
open GHZBallGeometry GHZBallLattice GHZLinearHash EndpointGHZ

private theorem cancel_mesh {p H D K N W G q v : ℝ}
    (hp : 0<p) (hH : 0<H) (hD : 0<D) (hW : 0≤W) (hK : 0≤K) (_hG : 0≤G)
    (scale : p*H*(2*D)=v) (cap : K*(D*H) ≤ G*v)
    (count : q*v^2 ≤ N*H^2) (round : N*p ≤ W*(p+K)^3) :
    4*D^2*q ≤ W*(1+2*G)^3 := by
  subst v
  have cap' : K ≤ 2*p*G := (le_of_mul_le_mul_right (by linarith only [cap] : K*(D*H) ≤ (2*p*G)*(D*H)) (by positivity))
  have count' : (4*D^2*q)*p^2 ≤ N := by
    apply le_of_mul_le_mul_right (a:=H^2) _ (by positivity)
    calc
      _ = q*(p*H*(2*D))^2 := by ring
      _ ≤ _ := count
  apply le_of_mul_le_mul_right (a:=p^3) _ (by positivity)
  calc
    _ = ((4*D^2*q)*p^2)*p := by ring
    _ ≤ N*p := mul_le_mul_of_nonneg_right count' hp.le
    _ ≤ W*(p+K)^3 := round
    _ ≤ W*(p+2*p*G)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hW
    _ = _ := by ring

private theorem at_mesh {n p : ℕ} [Fact p.Prime] {h : ℝ} (hh : 0<h)
    (scale : (p:ℝ)*h^n*(2*2^n)=unitVolume n) (width : 2*(1/h+3*n)<p) :
    4*(2^n:ℝ)^2*successProbability n ≤ (GHZRate.W n:ℝ)*(1+2*(1+5*n*h)^n)^3 := by
  classical
  let S := lattice n h
  let f (r : Bits n) := (S.filter fun u => parity u=r).card
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have cap (s : Bits n) : f s ≤ f r := hr s (Finset.mem_univ s)
  let z : Word n := 0
  have hzero : point h z = 0 := by ext i; simp [z,point]
  have hz : z ∈ S := (mem_lattice hh _).mpr (by rw [hzero,norm_zero]; positivity)
  have hK : 0<f r := lt_of_lt_of_le
    (Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩ : 0 < f (parity z)) (cap _)
  have R := GHZBallRounding.ball_rounding S hK cap (separates hh width)
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : 1≤(f r:ℝ) := by exact_mod_cast hK
  have hW : 0≤(GHZRate.W n:ℝ) := by positivity
  apply cancel_mesh (H:=h^n) (K:=(f r:ℝ)) (N:=((pairs S).card:ℝ)) hp
    (by positivity) (by positivity) hW (by positivity) (by positivity) scale
  · simpa only [mul_pow] using parity_volume_le hh r
  · rw [successProbability,div_mul_cancel₀ _ (pow_ne_zero _ (unitVolume_pos n).ne')]
    exact joint_volume_le hh
  · have H := (div_le_iff₀ (show 0<((p:ℝ)+f r-1)^3 by positivity [show 0<(p:ℝ)+f r-1 by linarith])).mp R
    exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) hW)

/-- Mesh sizes matched to prime moduli with a prescribed limiting parity density. -/
theorem fine_prime_mesh {n : ℕ} (hn : 2≤n) (c : ℝ) (hc : 0<c) :
    ∃ (p : ℕ → ℕ) (h : ℕ → ℝ), (∀ j, (p j).Prime) ∧ (∀ j, 0<h j) ∧
      (∀ j, (p j:ℝ)*(h j)^n=c) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, 2*(1/h j+3*n)<(p j:ℝ) := by
  let p (j : ℕ) := (Nat.exists_infinite_primes j).choose
  have prime (j : ℕ) : (p j).Prime := (Nat.exists_infinite_primes j).choose_spec.2
  have ptop : Tendsto (fun j => (p j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => by exact_mod_cast (Nat.exists_infinite_primes j).choose_spec.1)
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  let h (j : ℕ) : ℝ := (c/(p j:ℝ))^((n:ℝ)⁻¹)
  have ppos (j : ℕ) : 0<(p j:ℝ) := by exact_mod_cast (prime j).pos
  have hpos (j : ℕ) : 0<h j := Real.rpow_pos_of_pos (div_pos hc (ppos j)) _
  have scale (j : ℕ) : (p j:ℝ)*(h j)^n=c := by
    dsimp only [h]; rw [Real.rpow_inv_natCast_pow (div_nonneg hc.le (ppos j).le) (by omega)]
    field_simp [(ppos j).ne']
  have hzero : Tendsto h atTop (𝓝 0) := by
    have lo : Tendsto (fun j => c/(p j:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ptop
    have he : 0<(n:ℝ)⁻¹ := by positivity [show 0<n by omega]
    simpa [h,Real.zero_rpow he.ne'] using lo.rpow_const (Or.inr he.le)
  have kpos : n-1 ≠ 0 := by omega
  have lzero : Tendsto (fun j => (2+6*(n:ℝ)*h j)*(h j)^(n-1)) atTop (𝓝 0) := by
    simpa [zero_pow kpos] using ((tendsto_const_nhds (x:=(2:ℝ))).add
      (hzero.const_mul (6*(n:ℝ)))).mul (hzero.pow (n-1))
  have width : ∀ᶠ j in atTop, 2*(1/h j+3*n)<(p j:ℝ) := by
    filter_upwards [lzero.eventually_lt_const hc] with j hj
    have hpow : h j*h j^(n-1)=h j^n := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]
    apply lt_of_mul_lt_mul_right (a:=h j) _ (hpos j).le
    apply lt_of_mul_lt_mul_right (a:=(h j)^(n-1)) _ (by positivity [hpos j])
    calc
      _ = (2+6*(n:ℝ)*h j)*h j^(n-1) := by field_simp [(hpos j).ne']; ring
      _ < c := hj
      _ = _ := by rw [←scale j, mul_assoc, hpow]
  exact ⟨p,h,prime,hpos,scale,hzero,width⟩

private theorem large_dimension {n : ℕ} (hn : 2 ≤ n) :
    4*(2^n:ℝ)^2*successProbability n ≤ (GHZRate.W n:ℝ)*27 := by
  let c := unitVolume n / (2*2^n)
  have hc : 0<c := div_pos (unitVolume_pos n) (by positivity)
  obtain ⟨p,h,prime,hpos,scale,hzero,width⟩ := fine_prime_mesh hn c hc
  have lim : Tendsto (fun j => (GHZRate.W n:ℝ)*(1+2*(1+5*n*h j)^n)^3) atTop
      (𝓝 ((GHZRate.W n:ℝ)*27)) := by
    convert (((((hzero.const_mul (5*(n:ℝ))).const_add 1).pow n).const_mul 2).const_add 1).pow 3
      |>.const_mul (GHZRate.W n:ℝ) using 1; norm_num
  apply ge_of_tendsto lim
  filter_upwards [width] with j hj
  letI : Fact (p j).Prime := ⟨prime j⟩
  apply at_mesh (hpos j) _ hj
  rw [scale]; exact div_mul_cancel₀ _ (by positivity)

theorem ball_probability (n : ℕ) :
    (4/27:ℝ)*successProbability n ≤ (GHZRate.W n:ℝ)/4^n := by
  have hp : successProbability n ≤ 1 := by
    apply (div_le_one (by positivity [unitVolume_pos n])).mpr
    have sub : successRegion n ⊆ unitBall n ×ˢ unitBall n := by
      intro z hz
      exact ⟨by simpa [unitBall,Metric.mem_closedBall,dist_zero_right] using hz.1,
        by simpa [unitBall,Metric.mem_closedBall,dist_zero_right] using hz.2.1⟩
    have M := measureReal_mono (μ:=volume) sub (by
      rw [Measure.volume_eq_prod,Measure.prod_prod]; exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne)
    simpa [Measure.real,Measure.volume_eq_prod,Measure.prod_prod,unitVolume,pow_two] using M
  by_cases hn : 2≤n
  · have H := large_dimension hn
    rw [←pow_mul, Nat.mul_comm n 2, pow_mul] at H
    norm_num at H
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [H]
  · have hW : 1 ≤ (GHZRate.W n:ℝ) := by exact_mod_cast (GHZRate.W_pos n)
    interval_cases n <;> norm_num only [pow_zero,pow_one,div_one] <;> linarith

end SumDifference.GHZBallTransfer
