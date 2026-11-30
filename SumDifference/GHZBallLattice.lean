/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZBallSpace
import SumDifference.GHZLinearHash
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod

/-! Rounding the Euclidean ball construction onto a mesh. -/
namespace SumDifference.GHZBallLattice
open MeasureTheory Set GHZBallGeometry GHZLinearHash EndpointGHZ
open scoped Classical
noncomputable section

def point {n} (h : ℝ) (w : Word n) : Space n :=
  WithLp.toLp 2 (fun i => (w i:ℝ)*h)

def cell {n} (h d : ℝ) (w : Word n) : Set (Space n) :=
  WithLp.ofLp ⁻¹' (univ.pi fun i => Ico ((w i:ℝ)*h) ((w i:ℝ)*h+d))

private theorem mem_cell {n} (x : Space n) (h d : ℝ) (w : Word n) :
    x ∈ cell h d w ↔ ∀ i, (w i:ℝ)*h≤x i ∧ x i < (w i:ℝ)*h+d := by simp [cell,Set.mem_pi]

private theorem measurable_cell {n} (h d : ℝ) (w : Word n) : MeasurableSet (cell h d w) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).preimage (PiLp.volume_preserving_ofLp (Fin n)).measurable

theorem vol_cell {n} (h d : ℝ) (hd : 0≤d) (w : Word n) :
    volume (cell h d w) = ENNReal.ofReal (d^n) := by
  rw [cell,(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet, Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow hd]

theorem norm_of_coord {n} {x : Space n} {d : ℝ} (hd : 0≤d) (h : ∀ i, |x i|≤d) :
    ‖x‖ ≤ n*d := by
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.real_norm_sq_eq]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (f:= fun i => (x i)^2) (g:= fun _ => d^2)
    (fun i _ => (sq_le_sq).mpr (by simpa [abs_of_nonneg hd] using h i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hN : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by cases n <;> nlinarith)
  nlinarith only [hsum,mul_le_mul_of_nonneg_right hN (sq_nonneg d)]

theorem dist_cell {n} {x : Space n} {h d : ℝ} {w : Word n} (hd : 0≤d)
    (hx : x∈cell h d w) : ‖x-point h w‖ ≤ n*d := by
  apply norm_of_coord hd
  intro i
  obtain ⟨hl,hu⟩ := (mem_cell ..).mp hx i
  change |x i - (w i:ℝ)*h|≤d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def latticeFloor {n} (h : ℝ) (x : Space n) : Word n := fun i => ⌊x i / h⌋

theorem mem_floor_cell {n} {h : ℝ} (hh : 0<h) (x : Space n) :
    x ∈ cell h h (latticeFloor h x) := by
  apply (mem_cell ..).mpr
  intro i
  constructor
  · exact (le_div_iff₀ hh).mp (Int.floor_le _)
  · have H := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i/h))
    simpa [latticeFloor,add_mul] using H

private def cap (n : ℕ) (h : ℝ) : ℤ := ⌈1/h+3*n⌉

def lattice (n : ℕ) (h : ℝ) : Finset (Word n) :=
  (Finset.Icc (fun _ => -cap n h) (fun _ => cap n h)).filter
    (fun w => ‖point h w‖ ≤ 1+3*n*h)

private theorem coord_bounds {n} {h : ℝ} (hh : 0<h) {w : Word n}
    (hw : ‖point h w‖ ≤ 1+3*n*h) (i : Fin n) :
    -(1/h+3*n) ≤ (w i:ℝ) ∧ (w i:ℝ) ≤ 1/h+3*n := by
  have hc := PiLp.norm_apply_le (point h w) i
  change |(w i:ℝ)*h| ≤ _ at hc
  have H := abs_le.mp (hc.trans hw)
  constructor <;> apply (le_of_mul_le_mul_right _ hh) <;> field_simp at * <;> nlinarith

theorem mem_lattice {n} {h : ℝ} (hh : 0<h) (w : Word n) :
    w∈lattice n h ↔ ‖point h w‖ ≤ 1+3*n*h := by
  rw [lattice,Finset.mem_filter]
  constructor
  · exact And.right
  · intro hw
    refine ⟨Finset.mem_Icc.mpr ⟨fun i => ?_,fun i => ?_⟩,hw⟩
    all_goals
      have hc := coord_bounds hh hw i
      have hr : 1/h+3*n ≤ (cap n h:ℝ) := Int.le_ceil _
    · exact_mod_cast (show -(cap n h:ℝ) ≤ w i by linarith)
    · exact_mod_cast (show (w i:ℝ) ≤ cap n h by linarith)

theorem separates {n p : ℕ} {h : ℝ} (hh : 0<h) (width : 2*(1/h+3*n)<p)
    (u : Word n) (hu : u ∈ lattice n h) (v : Word n) (hv : v ∈ lattice n h)
    (hne : u ≠ v) : ∃ i, (u i : ZMod p) ≠ (v i : ZMod p) := by
  by_contra! same
  apply hne
  funext i
  by_contra ne
  have hd := (ZMod.intCast_eq_intCast_iff ..).mp (same i)
  have hdiff : v i - u i ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have ha := Int.natAbs_le_of_dvd_ne_zero hd.dvd hdiff
  have hab : (p:ℝ) ≤ |(v i:ℝ)-(u i:ℝ)| := by
    have H : (p:ℤ) ≤ |v i-u i| := by
      rw [← Int.natCast_natAbs]; exact_mod_cast ha
    exact_mod_cast H
  have U := coord_bounds hh ((mem_lattice hh u).mp hu) i
  have V := coord_bounds hh ((mem_lattice hh v).mp hv) i
  exact (not_lt_of_ge hab) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem point_add {n} (h : ℝ) (u v : Word n) :
    point h (u+v) = point h u + point h v := by
  ext i
  change (((u i + v i : ℤ) : ℝ) * h) = _
  push_cast; exact add_mul .. 

def pairs {n} (S : Finset (Word n)) := (S ×ˢ S).filter (fun z => z.1+z.2∈S)

theorem joint_volume_le {n} {h : ℝ} (hh : 0<h) :
    (volume (successRegion n)).toReal ≤ ((pairs (lattice n h)).card : ℝ) * (h^n)^2 := by
  let E := pairs (lattice n h)
  let boxes (z : Word n × Word n) := cell h h z.1 ×ˢ cell h h z.2
  have sub : successRegion n ⊆ ⋃ z∈E, boxes z := by
    rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
    let u := latticeFloor h x
    let v := latticeFloor h y
    have dx := dist_cell hh.le (mem_floor_cell hh x)
    have dy := dist_cell hh.le (mem_floor_cell hh y)

    have err (a b : Space n) : ‖b‖ ≤ ‖a‖ + ‖a-b‖ := by simpa [norm_sub_rev a b] using norm_le_norm_add_norm_sub a b
    have eu : ‖x-point h u‖ ≤ n*h := dx
    have ev : ‖y-point h v‖ ≤ n*h := dy
    have both : ‖(x+y)-(point h u+point h v)‖ ≤ 2*n*h := by
      rw [show x+y-(point h u+point h v) = (x-point h u)+(y-point h v) by abel]
      linarith [norm_add_le (x-point h u) (y-point h v)]
    refine Set.mem_iUnion.mpr ⟨(u,v),Set.mem_iUnion.mpr ⟨?_,mem_floor_cell hh x,mem_floor_cell hh y⟩⟩
    apply Finset.mem_filter.mpr
    have nh : 0≤(n:ℝ)*h := by positivity
    exact ⟨Finset.mem_product.mpr ⟨(mem_lattice hh u).mpr (by linarith [err x (point h u)]),
      (mem_lattice hh v).mpr (by linarith [err y (point h v)])⟩,
      (mem_lattice hh (u+v)).mpr (by rw [point_add]; linarith [err (x+y) (point h u+point h v)])⟩
  have vol (z) : volume (boxes z) = ENNReal.ofReal ((h^n)^2) := by
    simp [boxes,Measure.volume_eq_prod,Measure.prod_prod,vol_cell _ _ hh.le,pow_two,ENNReal.ofReal_mul (pow_nonneg hh.le n)]
  have hu := (measure_mono (μ:=volume) sub).trans (measure_biUnion_finset_le E boxes)
  simp_rw [vol] at hu
  simpa [E,ENNReal.toReal_ofReal (sq_nonneg _),nsmul_eq_mul] using
    ENNReal.toReal_mono (by simp [nsmul_eq_mul]; finiteness) hu

private theorem bit_cast (x : ℤ) : bit x = (x : ZMod 2) := by
  calc
    bit x = (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (x : ZMod 4) := by
      rw [ZMod.castHom_apply,ZMod.cast_eq_val]; rfl
    _ = _ := map_intCast _ _

private theorem disjoint_parity_cells {n} {h : ℝ} (hh : 0<h) {u v : Word n}
    (he : parity u=parity v) (hne : u≠v) : Disjoint (cell h (2*h) u) (cell h (2*h) v) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  funext i
  have par := congrFun he i
  change bit (u i)=bit (v i) at par
  rw [bit_cast,bit_cast,ZMod.intCast_eq_intCast_iff] at par
  have U := (mem_cell ..).mp hx i
  have V := (mem_cell ..).mp hy i
  have low : (u i:ℝ) < v i+2 := (lt_of_mul_lt_mul_right (by nlinarith only [U.1,V.2] : (u i:ℝ)*h < ((v i:ℝ)+2)*h) hh.le)
  have high : (v i:ℝ) < u i+2 := (lt_of_mul_lt_mul_right (by nlinarith only [V.1,U.2] : (v i:ℝ)*h < ((u i:ℝ)+2)*h) hh.le)
  have a : u i < v i+2 := by exact_mod_cast low
  have b : v i < u i+2 := by exact_mod_cast high
  change u i % 2 = v i % 2 at par
  omega

theorem parity_volume_le {n} {h : ℝ} (hh : 0<h) (r : Bits n) :
    (((lattice n h).filter (fun u => parity u=r)).card:ℝ) * (2*h)^n ≤
      (1+5*n*h)^n * unitVolume n := by
  let F := (lattice n h).filter (fun u => parity u=r)
  let B := Metric.closedBall (0 : Space n) (1+5*n*h)
  have dis : (F : Set (Word n)).PairwiseDisjoint (cell h (2*h)) := by
    intro u hu v hv hn
    exact disjoint_parity_cells hh ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) hn
  have sub : (⋃ u ∈ F, cell h (2*h) u) ⊆ B := by
    intro x hx
    obtain ⟨u,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hu,hxu⟩ := Set.mem_iUnion.mp hx
    have h0 := (mem_lattice hh u).mp (Finset.mem_filter.mp hu).1
    have h1 := dist_cell (by positivity) hxu
    have h2 := norm_le_norm_add_norm_sub (point h u) x
    rw [norm_sub_rev] at h2
    change dist x 0 ≤ _
    rw [dist_zero_right]; linarith
  have hb := measureReal_mono (μ:=volume) sub (by exact measure_closedBall_lt_top.ne)
  rw [measureReal_biUnion_finset dis (fun _ _ => measurable_cell ..)
    (fun w _ => by rw [vol_cell _ _ (by positivity) w]; simp)] at hb
  have unit (w : Word n) : volume.real (cell h (2*h) w) = (2*h)^n := by
    rw [Measure.real,vol_cell _ _ (by positivity),ENNReal.toReal_ofReal (by positivity)]
  simp_rw [unit] at hb
  have hr : 0≤1+5*(n:ℝ)*h := by positivity
  change _ ≤ volume.real (Metric.closedBall 0 _) at hb
  rw [Measure.addHaar_real_closedBall' volume _ hr,finrank_euclideanSpace_fin] at hb
  simpa only [F, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,unitVolume,unitBall,Measure.real] using hb

end
end SumDifference.GHZBallLattice
