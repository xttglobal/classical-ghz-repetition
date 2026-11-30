/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.WeightedEndpoint
import Foundations.Entropy.FiniteEntropy
import Mathlib.GroupTheory.Index

/-! The classical weighted endpoint on every affine subgroup of a finite
subgroup of an abelian group squared, including groups with even torsion. -/

noncomputable section
open scoped Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.Endpoint.Subgroups

variable {G : Type*} [AddCommGroup G]
variable (H : AddSubgroup (G × G))

def horizontal := H.comap (AddMonoidHom.inl G G)
def vertical := H.comap (AddMonoidHom.inr G G)
def common := horizontal H ⊓ vertical H
def diagonal := H.comap ((AddMonoidHom.id G).prod (AddMonoidHom.id G))
def antidiagonal := H.comap ((AddMonoidHom.id G).prod (-(AddMonoidHom.id G)))

private theorem finite_param [Finite H] (e : G →+ G × G) (he : Function.Injective e) :
    Finite (H.comap e) :=
  Finite.of_injective (fun x : H.comap e => (⟨e x,x.property⟩ : H))
    (fun _ _ h => Subtype.ext (he (congrArg Subtype.val h)))

local instance [Finite H] : Finite (horizontal H) :=
  finite_param H _ (fun _ _ h => congrArg Prod.fst h)

local instance [Finite H] : Finite (vertical H) :=
  finite_param H _ (fun _ _ h => congrArg Prod.snd h)

local instance [Finite H] : Finite (diagonal H) :=
  finite_param H _ (fun _ _ h => congrArg Prod.fst h)

local instance [Finite H] : Finite (antidiagonal H) :=
  finite_param H _ (fun _ _ h => congrArg Prod.fst h)

local instance [Finite H] : Finite (common H) :=
  Finite.of_injective (fun x : common H => (⟨x,x.property.1⟩ : horizontal H))
    (fun _ _ h => Subtype.ext (congrArg (fun y : horizontal H => (y:G)) h))

local instance (L M : AddSubgroup G) [Finite L] [Finite M] : Finite (L.prod M) :=
  Finite.of_injective _ (L.prodEquiv M).injective

private theorem square_le : (common H).prod (common H) ≤ H := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hx' : (x,0) ∈ H := hx.1
  have hy' : (0,y) ∈ H := hy.2
  simpa using H.add_mem hx' hy'

private theorem common_le_diagonal : common H ≤ diagonal H := fun _ hx =>
  square_le H ⟨hx,hx⟩

private theorem common_le_antidiagonal : common H ≤ antidiagonal H := fun _ hx =>
  square_le H ⟨hx,(common H).neg_mem hx⟩

private def assemble :
    (horizontal H × vertical H × antidiagonal H) →+ H where
  toFun := fun ⟨u,w,t⟩ => ⟨((u:G) + t, (w:G) - t), by
    have hu : ((u:G),0) ∈ H := u.property
    have hw : (0,(w:G)) ∈ H := w.property
    have ht : ((t:G),-(t:G)) ∈ H := t.property
    simpa [sub_eq_add_neg] using H.add_mem (H.add_mem hu hw) ht⟩
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> abel

private def assembleKerEquiv : (assemble H).ker ≃ common H where
  toFun z := ⟨z.1.2.2, by
    obtain ⟨⟨u,w,t⟩,hz⟩ := z
    have hp : ((u:G)+(t:G),(w:G)-(t:G)) = 0 :=
      congrArg Subtype.val (AddMonoidHom.mem_ker.mp hz)
    have h₁ : (u:G) = -(t:G) := eq_neg_of_add_eq_zero_left (congrArg Prod.fst hp)
    have h₂ : (w:G) = (t:G) := sub_eq_zero.mp (congrArg Prod.snd hp)
    exact ⟨by simpa [h₁] using (horizontal H).neg_mem u.property,
      h₂ ▸ w.property⟩⟩
  invFun t := ⟨(⟨-(t:G),(horizontal H).neg_mem t.property.1⟩,
    ⟨t,t.property.2⟩,⟨t,common_le_antidiagonal H t.property⟩), by
    apply AddMonoidHom.mem_ker.mpr
    exact Subtype.ext (by simp [assemble])⟩
  left_inv := by
    rintro ⟨⟨u,w,t⟩,hz⟩
    have hp : ((u:G)+(t:G),(w:G)-(t:G)) = 0 :=
      congrArg Subtype.val (AddMonoidHom.mem_ker.mp hz)
    have h₁ : (u:G) = -(t:G) := eq_neg_of_add_eq_zero_left (congrArg Prod.fst hp)
    have h₂ : (w:G) = (t:G) := sub_eq_zero.mp (congrArg Prod.snd hp)
    exact Subtype.ext (Prod.ext (Subtype.ext h₁.symm) (Prod.ext (Subtype.ext h₂.symm) rfl))
  right_inv _ := rfl

private theorem domain_card {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

theorem three_kernel_card [Finite H] :
    Nat.card (horizontal H) * Nat.card (vertical H) * Nat.card (antidiagonal H) ≤
      Nat.card (common H) * Nat.card H := by
  have h := domain_card (assemble H)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_congr (assembleKerEquiv H)] at h
  rw [mul_assoc,h]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private theorem prod_card (L M : AddSubgroup G) :
    Nat.card (L.prod M) = Nat.card L * Nat.card M := by
  rw [Nat.card_congr (L.prodEquiv M).toEquiv, Nat.card_prod]

theorem square_card [Finite H] : Nat.card (common H) * Nat.card (common H) ≤ Nat.card H := by
  rw [← prod_card]
  exact AddSubgroup.card_le_of_le (square_le H)

private def fstHom := AddMonoidHom.fst G G
private def sndHom := AddMonoidHom.snd G G
private def plusHom : G × G →+ G := fstHom + sndHom
private def minusHom : G × G →+ G := fstHom - sndHom

private def kernelParam (f : G × G →+ G) (e : G →+ G × G) (p : G × G → G)
    (h₁ : ∀ x, f (e x) = 0) (h₂ : ∀ x, p (e x) = x)
    (h₃ : ∀ z, f z = 0 → e (p z) = z) : (f.comp H.subtype).ker ≃ H.comap e where
  toFun z := ⟨p z.1, by
    change e (p z.1) ∈ H
    rw [h₃ z.1 z.property]
    exact z.1.property⟩
  invFun x := ⟨⟨e x,x.property⟩,h₁ x⟩
  left_inv z := Subtype.ext (Subtype.ext (h₃ z.1 z.property))
  right_inv x := Subtype.ext (h₂ x)

private theorem projection_kernels :
    Nat.card ((fstHom (G := G)).comp H.subtype).ker = Nat.card (vertical H) ∧
    Nat.card ((sndHom (G := G)).comp H.subtype).ker = Nat.card (horizontal H) ∧
    Nat.card ((plusHom (G := G)).comp H.subtype).ker = Nat.card (antidiagonal H) ∧
    Nat.card ((minusHom (G := G)).comp H.subtype).ker = Nat.card (diagonal H) := by
  refine ⟨Nat.card_congr (kernelParam H _ _ Prod.snd (fun _ => rfl) (fun _ => rfl) ?_),
    Nat.card_congr (kernelParam H _ _ Prod.fst (fun _ => rfl) (fun _ => rfl) ?_),
    Nat.card_congr (kernelParam H _ _ Prod.fst (fun x => add_neg_cancel x) (fun _ => rfl) ?_),
    Nat.card_congr (kernelParam H _ _ Prod.fst (fun x => sub_self x) (fun _ => rfl) ?_)⟩
  · rintro ⟨x,y⟩ (hx : x = 0); exact Prod.ext hx.symm rfl
  · rintro ⟨x,y⟩ (hy : y = 0); exact Prod.ext rfl hy.symm
  · rintro ⟨x,y⟩ (h : x+y = 0); exact Prod.ext rfl (neg_eq_of_add_eq_zero_right h)
  · rintro ⟨x,y⟩ (h : x-y = 0); exact Prod.ext rfl (sub_eq_zero.mp h)

private def groupLaw (A : Type*) [Finite A] [Nonempty A] : FiniteLaw A :=
  letI := Fintype.ofFinite A
  uniform Finset.univ Finset.univ_nonempty

private def logCard (A : Type*) := Real.log (Nat.card A : ℝ)

private theorem entropy_groupLaw (A : Type*) [Finite A] [Nonempty A] :
    entropy (groupLaw A) = logCard A := by
  letI := Fintype.ofFinite A
  simp [groupLaw, logCard, Nat.card_eq_fintype_card]

private theorem entropy_uniform_hom {A B : Type*} [AddGroup A] [AddGroup B]
    [Finite A] (f : A →+ B) :
    entropy (map f (groupLaw A)) = logCard A - logCard f.ker := by
  classical
  letI := Fintype.ofFinite A
  letI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  letI := Fintype.ofFinite f.range
  let r := f.rangeRestrict
  have he : map r (groupLaw A) = groupLaw f.range := by
    apply ext_mass
    intro y
    obtain ⟨x,hx⟩ := f.rangeRestrict_surjective y
    subst y
    have hf : (Finset.univ.filter (fun z => r z = f.rangeRestrict x)).card = Nat.card f.ker := by
      rw [← Nat.card_eq_finsetCard]
      apply Nat.card_congr
      refine (Equiv.subtypeEquivRight (fun z => ?_)).trans (f.fiberEquivKer x)
      simp [r, Subtype.ext_iff]
    rw [mass_map]
    simp only [groupLaw, support_uniform, mass_uniform, Finset.mem_univ, if_true, Finset.card_univ]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, hf]
    have hc := domain_card f
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc, Nat.cast_mul]
    have hk : (Nat.card f.ker : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hr : (Nat.card f.range : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    field_simp
  have hem : entropy (map f (groupLaw A)) = logCard f.range := by
    change entropy (map (Subtype.val ∘ r) (groupLaw A)) = _
    rw [← map_comp, entropy_map_of_injective _ _ Subtype.val_injective, he, entropy_groupLaw]
  rw [hem]
  unfold logCard
  rw [domain_card f, Nat.cast_mul, Real.log_mul]
  · ring
  · exact_mod_cast Nat.card_pos.ne'
  · exact_mod_cast Nat.card_pos.ne'

/-- Uniform law on the affine coset with origin a and direction H. -/
def affineLaw [Finite H] (a : G × G) : FiniteLaw (G × G) :=
  map (fun x : H => a + x.val) (groupLaw H)

/-- Weighted endpoint functional evaluated on the four projections of a pair. -/
def pairScore (p : FiniteLaw (G × G)) : ℝ :=
  score beta (entropy (map (fun z => z.1-z.2) p)) (entropy p)
    (entropy (map (fun z => z.1+z.2) p)) (entropy (map Prod.fst p)) (entropy (map Prod.snd p))

private theorem affine_projection [Finite H] (a : G × G) (f : G × G →+ G) :
    entropy (map f (affineLaw H a)) = logCard H - logCard (f.comp H.subtype).ker := by
  unfold affineLaw
  rw [map_comp]
  have h : f ∘ (fun x : H => a + x.val) = ((f a + ·) ∘ (f.comp H.subtype)) := by
    funext x
    exact f.map_add _ _
  rw [h, ← map_comp, entropy_map_of_injective _ _ (add_right_injective _)]
  exact entropy_uniform_hom _

private theorem affine_score_formula [Finite H] (a : G × G) :
    pairScore (affineLaw H a) = score beta (logCard H - logCard (diagonal H))
      (logCard H) (logCard H - logCard (antidiagonal H))
      (logCard H - logCard (vertical H)) (logCard H - logCard (horizontal H)) := by
  obtain ⟨hv,hu,ht,hd⟩ := projection_kernels H
  have hj : entropy (affineLaw H a) = logCard H := by
    rw [affineLaw, entropy_map_of_injective, entropy_groupLaw]
    exact fun _ _ he => Subtype.ext (add_left_cancel he)
  change score beta (entropy (map (minusHom (G := G)) _)) _
      (entropy (map (plusHom (G := G)) _)) (entropy (map (fstHom (G := G)) _))
      (entropy (map (sndHom (G := G)) _)) = _
  simp only [affine_projection, hj, logCard, hu, hv, ht, hd]

private theorem logCard_mono {A B : Type*} [Nonempty A] [Finite A] (h : Nat.card A ≤ Nat.card B) :
    logCard A ≤ logCard B :=
  Real.log_le_log (by exact_mod_cast Nat.card_pos (α := A)) (by exact_mod_cast h)

private theorem logCard_prod (L M : AddSubgroup G) [Finite L] [Finite M] :
    logCard (L.prod M) = logCard L + logCard M := by
  unfold logCard
  rw [prod_card,Nat.cast_mul,Real.log_mul] <;> exact_mod_cast Nat.card_pos.ne'

private theorem card_pos_real {A : Type*} [Finite A] [Nonempty A] : 0 < (Nat.card A : ℝ) := by
  exact_mod_cast Nat.card_pos (α := A)

/-- Exact deficit on every subgroup coset, as a sum of logarithms of indices. -/
theorem affine_deficit [Finite H] (a : G × G) :
    let n : ℝ := Nat.card H
    let g : ℝ := Nat.card (common H)
    let u : ℝ := Nat.card (horizontal H)
    let w : ℝ := Nat.card (vertical H)
    let t : ℝ := Nat.card (antidiagonal H)
    let d : ℝ := Nat.card (diagonal H)
    (-pairScore (affineLaw H a)) = (beta-5/3) * Real.log (n/(g*g)) +
      (2/3)*Real.log (g*n/(u*w*t)) + (2-beta)*(Real.log (t/g) + Real.log (d/g)) := by
  dsimp only
  rw [affine_score_formula]
  unfold score logCard
  simp only [Real.log_div card_pos_real.ne' (mul_pos card_pos_real card_pos_real).ne',
    Real.log_div (mul_pos card_pos_real card_pos_real).ne'
      (mul_pos (mul_pos card_pos_real card_pos_real) card_pos_real).ne',
    Real.log_div card_pos_real.ne' card_pos_real.ne',
    Real.log_mul (mul_pos card_pos_real card_pos_real).ne' card_pos_real.ne',
    Real.log_mul card_pos_real.ne' card_pos_real.ne']
  ring

/-- Quantitative bound by the index of the largest common-axis square. -/
theorem affine_penalty [Finite H] (a : G × G) :
    pairScore (affineLaw H a) ≤ -(beta-5/3) *
      (Real.log (Nat.card H : ℝ) - 2*Real.log (Nat.card (common H) : ℝ)) := by
  have h := three_kernel_card H
  have hsum := Real.log_le_log (mul_pos (mul_pos (card_pos_real (A := horizontal H))
    (card_pos_real (A := vertical H))) (card_pos_real (A := antidiagonal H))) (by exact_mod_cast h :
      (Nat.card (horizontal H):ℝ)*Nat.card (vertical H)*Nat.card (antidiagonal H) ≤
        Nat.card (common H)*Nat.card H)
  rw [Real.log_mul (mul_pos card_pos_real card_pos_real).ne' card_pos_real.ne',
    Real.log_mul card_pos_real.ne' card_pos_real.ne',
    Real.log_mul card_pos_real.ne' card_pos_real.ne'] at hsum
  have hw := sub_nonneg.mpr beta_bounds.2.le
  have ht := mul_le_mul_of_nonneg_left
    (logCard_mono (AddSubgroup.card_le_of_le (common_le_antidiagonal H))) hw
  have hd := mul_le_mul_of_nonneg_left
    (logCard_mono (AddSubgroup.card_le_of_le (common_le_diagonal H))) hw
  rw [affine_score_formula]
  unfold logCard at *
  unfold score
  linarith

theorem affine_nonpos [Finite H] (a : G × G) : pairScore (affineLaw H a) ≤ 0 := by
  apply (affine_penalty H a).trans
  apply mul_nonpos_of_nonpos_of_nonneg (by linarith [beta_bounds.1])
  have h := logCard_mono (AddSubgroup.card_le_of_le (square_le H))
  rw [logCard_prod] at h
  change 0 ≤ logCard H - 2*logCard (common H)
  linarith

/-- The equality cases are exactly the translates of subgroup squares. -/
theorem affine_eq_zero_iff [Finite H] (a : G × G) :
    pairScore (affineLaw H a) = 0 ↔ ∃ L : AddSubgroup G, H = L.prod L := by
  constructor
  · intro he
    have h := affine_penalty H a
    rw [he] at h
    have hc : logCard H ≤ logCard (common H) + logCard (common H) := by
      by_contra! hn
      have hn' : 0 < logCard H - 2*logCard (common H) := by linarith
      exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (by linarith [beta_bounds.1]) hn')
    rw [← logCard_prod] at hc
    have hcard : Nat.card H ≤ Nat.card ((common H).prod (common H)) := by
      exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast Nat.card_pos (α := H))
        (by exact_mod_cast Nat.card_pos (α := (common H).prod (common H)))).mp hc
    exact ⟨common H,(AddSubgroup.eq_of_le_of_card_ge (square_le H) hcard).symm⟩
  · rintro ⟨L,rfl⟩
    letI : Finite L := Finite.of_injective (fun x : L =>
      (⟨(x,x),x.property,x.property⟩ : L.prod L))
      (fun _ _ h => Subtype.ext (congrArg (fun q : L.prod L => q.val.1) h))
    have hu : horizontal (L.prod L) = L := by ext x; change (x ∈ L ∧ 0 ∈ L) ↔ _; simp
    have hv : vertical (L.prod L) = L := by ext x; change (0 ∈ L ∧ x ∈ L) ↔ _; simp
    have hd : diagonal (L.prod L) = L := by ext x; change (x ∈ L ∧ x ∈ L) ↔ _; simp
    have ht : antidiagonal (L.prod L) = L := by ext x; change (x ∈ L ∧ -x ∈ L) ↔ _; simp
    rw [affine_score_formula, hu, hv, hd, ht, logCard_prod]
    unfold score
    ring

end SumDifference.Endpoint.Subgroups

