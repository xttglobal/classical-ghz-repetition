/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZLinearHash
import SumDifference.GHZRate
import SumDifference.FiniteSetApproximation

/-! From the type class of an integer-pair law to the asymptotic
number of wins. The fixed prefactor depends only on the finite alphabet. -/
noncomputable section
open scoped Classical BigOperators Topology
open Filter Finset Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.GHZTypeCoding
open GHZLinearHash GHZRate Homogenization

def rows : Fin 3 → (ℤ×ℤ) → ℤ := ![Prod.fst,Prod.snd,fun z => z.1+z.2]

private theorem image_orbit {α β : Type*} {n} [d : DecidableEq (Fin n → β)]
    (w : Fin n → α) (g : α → β) :
    (wordOrbit n w).image (fun v => g ∘ v)=wordOrbit n (g ∘ w) := by
  rw [← wordOrbit_image n w g]
  ext z
  simp only [mem_image]

/-- The prefactor is uniform over all lengths and all types on the fixed alphabet. -/
theorem orbit_packing {α : Type*} [Fintype α] (L : Fin 3 → α → ℤ)
    (hs : ∀ x,L 2 x=L 0 x+L 1 x) (hi : Function.Injective (fun x => (L 0 x,L 1 x))) :
    ∃ C : ℕ, 0<C ∧ ∀ (n : ℕ) (w : Fin n → α),
      (wordOrbit n w).card ≤ C*(univ.sup (fun i => wordFiberCard (L i ∘ w) bit))^2*W n := by
  classical
  let D := univ.sup (fun z : Fin 3×α×α => (L z.1 z.2.2-L z.1 z.2.1).natAbs)
  refine ⟨2*(2*(6+D))^2,by positivity,?_⟩
  intro n w
  let E := wordOrbit n w
  let R (i : Fin 3) (v : Fin n → α) := L i ∘ v
  let K := univ.sup (fun i => wordFiberCard (L i ∘ w) bit)
  have hk (i : Fin 3) : wordFiberCard (L i ∘ w) bit ≤ K := le_sup (f := fun j => wordFiberCard (L j ∘ w) bit) (mem_univ i)
  have kp : 0<K := (wordFiberCard_pos (L 0 ∘ w) bit).trans_le (hk 0)
  obtain ⟨p,hprime,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ((6+D)*K) (by positivity)
  letI : Fact p.Prime := ⟨hprime⟩
  have dp : D<p := lt_of_le_of_lt (by nlinarith [Nat.le_mul_of_pos_right (6+D) kp]) hlo
  have six : 6*K≤p := by nlinarith [Nat.zero_le (D*K)]
  have fibre (i : Fin 3) (e : Fin n → α) (he : e∈E) :
      (fibres E (R i) e).card ≤ K := by
    have mv := mem_image_of_mem (fun v => L i ∘ v) he
    change _ ∈ (wordOrbit n w).image _ at mv
    rw [image_orbit w (L i)] at mv
    have mb := mem_image_of_mem (fun v => bit ∘ v) mv
    rw [image_orbit (L i ∘ w) bit] at mb
    change ((E.image (R i)).filter (fun y => bit ∘ y=bit ∘ (L i ∘ e))).card ≤ K
    rw [show E.image (R i)=wordOrbit n (L i ∘ w) from image_orbit ..]
    apply le_trans _ (hk i)
    apply le_of_eq
    have eq := wordOrbit_filter_card_uniform n (L i ∘ w) bit _ mb
    apply Eq.trans _ eq
    apply congrArg Finset.card
    ext z
    simp only [mem_filter]
  obtain ⟨t,ht⟩ := pack (p:=p) E R (fun e => funext (fun j => hs (e j)))
    (fun e _ e' _ eq => funext (fun j => hi (Prod.ext (congrFun (congrArg Prod.fst eq) j)
      (congrFun (congrArg Prod.snd eq) j)))) fibre (by
      intro i e _ y hy ne
      obtain ⟨e',_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      by_contra! h
      apply ne
      funext j
      have bound : (L i (e j)-L i (e' j)).natAbs ≤ D := le_sup (f := fun z : Fin 3×α×α =>
        (L z.1 z.2.2-L z.1 z.2.1).natAbs) (mem_univ (i,e' j,e j))
      have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub (L i (e' j)) (L i (e j)) p).mp (h j)
      have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by simpa using bound.trans_lt dp)
      change L i (e' j)=L i (e j)
      omega) six
  calc
    _ ≤ 2*p^2*(EndpointGHZ.wins t).card := ht
    _ ≤ 2*(2*((6+D)*K))^2*W n := by gcongr; exact card_le_W _
    _ = _ := by dsimp [K]; ring

def conditionalRow (p : FiniteLaw (ℤ×ℤ)) (i : Fin 3) : ℝ :=
  entropy (map (rows i) p)-entropy (map (bit ∘ rows i) p)

/-- Unconditional type/hashing inequality for every finite integer pair law. -/
theorem entropy_bound (p : FiniteLaw (ℤ×ℤ)) :
    entropy p-2*univ.sup' (univ_nonempty : (univ : Finset (Fin 3)).Nonempty)
      (conditionalRow p) ≤ logGrowth := by
  classical
  let α := ↥p.support
  let L (i : Fin 3) (a : α) := rows i a
  obtain ⟨C,hC,hpack⟩ := orbit_packing L (fun _ => rfl)
    (fun _ _ he => Subtype.ext (Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he)))
  obtain ⟨w,hw,hrow⟩ := finiteWords_entropy_sequence (supportLaw p)
  have hj : Tendsto (fun n => Real.log ((wordOrbit (n+1) (w n)).card : ℝ)/((n:ℝ)+1))
      atTop (𝓝 (entropy p)) := by
    have h := entropy_map_of_injective (fun a : α => (a:ℤ×ℤ)) (supportLaw p) Subtype.val_injective
    rw [supportLaw_map_val] at h
    rwa [h]
  let f (n : ℕ) (i : Fin 3) := wordFiberCard (L i ∘ w n) bit
  have lf (i : Fin 3) : Tendsto (fun n => Real.log (f n i)/((n:ℝ)+1)) atTop (𝓝 (conditionalRow p i)) := by
    have a := hrow ℤ (L i)
    have b := hrow (ZMod 2) (bit ∘ L i)
    have obs {β : Type} (g : (ℤ×ℤ) → β) :
        map (g ∘ fun a : α => (a:ℤ×ℤ)) (supportLaw p)=map g p := by
      rw [←map_comp,supportLaw_map_val]
    change Tendsto _ _ (𝓝 (entropy (map (rows i ∘ _) (supportLaw p)))) at a
    rw [obs (rows i)] at a
    change Tendsto _ _ (𝓝 (entropy (map ((bit ∘ rows i) ∘ _) (supportLaw p)))) at b
    rw [obs (bit ∘ rows i)] at b
    apply (a.sub b).congr'
    filter_upwards [] with n
    rw [show Real.log (f n i)=_ from wordFiberCard_log (L i ∘ w n) bit,sub_div]
    rfl
  let scale (n : ℕ) := (n:ℝ)+1
  let maxr := univ.sup' (univ_nonempty : (univ : Finset (Fin 3)).Nonempty) (conditionalRow p)
  have lm : Tendsto (fun n => univ.sup' univ_nonempty (fun i => Real.log (f n i)/scale n))
      atTop (𝓝 maxr) := Filter.Tendsto.finset_sup'_nhds_apply univ_nonempty (fun i _ => lf i)
  have hinf : Tendsto scale atTop atTop := by
    simpa [scale,Function.comp_def] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1)
  have hc0 : Tendsto (fun n => Real.log (C:ℝ)/scale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinf
  have lim := (hj.sub (lm.const_mul 2)).sub hc0
  rw [sub_zero] at lim
  apply le_of_tendsto lim
  filter_upwards [] with n
  obtain ⟨i,_,hmax⟩ := exists_mem_eq_sup univ univ_nonempty (f n)
  have hn : 0<scale n := by dsimp [scale]; positivity
  have fp : 0 < f n i := wordFiberCard_pos _ _
  have wp := W_pos (n+1)
  have h := hpack (n+1) (w n)
  change _ ≤ C*(univ.sup (f n))^2*W (n+1) at h
  rw [hmax] at h
  have ep := (card_pos.mpr ⟨w n,wordOrbit_self_mem _ _⟩)
  have lh := Real.log_le_log (show (0:ℝ)<(wordOrbit (n+1) (w n)).card by exact_mod_cast ep)
    (show ((wordOrbit (n+1) (w n)).card:ℝ) ≤ (C:ℝ)*(f n i:ℝ)^2*W (n+1) by exact_mod_cast h)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at lh
  have up := le_sup' (s := univ) (fun j => Real.log (f n j)/scale n) (mem_univ i)
  have wg := growth_bound (n:=n+1) (by omega)
  push_cast at wg
  have hh := div_le_div_of_nonneg_right lh hn.le
  dsimp [scale] at *
  simp only [add_div,mul_div_assoc] at hh
  linarith only [hh,up,wg]

theorem entropy_le_log_four_mul_rho (p : FiniteLaw (ℤ×ℤ)) :
    entropy p-2*univ.sup' (univ_nonempty : (univ : Finset (Fin 3)).Nonempty)
      (conditionalRow p) ≤ Real.log (4*rho) := by
  rw [log_four_mul_rho]
  exact entropy_bound p

end SumDifference.GHZTypeCoding
