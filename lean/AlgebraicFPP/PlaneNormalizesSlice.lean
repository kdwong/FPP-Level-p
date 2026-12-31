import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowIsomorphism

/-! The normalizer of the even row algebra preserves the two tensor factors. -/
noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.TwoRows
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {A B : Subalgebra ℂ (End ℂ M)} {u : M}
  (h : TwoRows A B) (P : TopProjection A u) (hu : u ≠ 0)
local notation "V" => cyclic A u
local notation "X" => cyclic B u
local notation "f" => multiply A B u

/-- Preservation of the first row algebra under conjugation by a linear equivalence. -/
def Normalizes (A : Subalgebra ℂ (End ℂ M)) (S : M ≃ₗ[ℂ] M) : Prop :=
  ∀ a ∈ A, ∃ b ∈ A, ∀ m, S (a m) = b (S m)

include h in
theorem mul_at_first (x : X) :
    (f) ⟨u,self_mem A u⟩ x = x.val :=
  h.mul_left _ x A.one_mem rfl

include h P hu in
theorem mul_injective (v : V) (hv : v ≠ 0) : Function.Injective ((f) v) := by
  obtain ⟨a,ha⟩ := h.transitive P hu v ⟨u,self_mem A u⟩ hv
  intro x y he
  apply Subtype.ext
  rw [← h.mul_at_first x,← h.mul_at_first y,← ha,h.left,h.left,he]

variable [FiniteDimensional ℂ M] (S : M ≃ₗ[ℂ] M) (hS : Normalizes A S)

include h P hu hS in
theorem normalize_slice :
    ∃ (v : V) (q : (X) ≃ₗ[ℂ] (X)), ∀ x : X, S x.val = (f) v (q x) := by
  have hs : S.symm u ≠ 0 := fun e ↦ hu ((S.apply_symm_apply _).symm.trans
    ((congrArg S e).trans S.map_zero))
  obtain ⟨a,ha,hm,hn⟩ := h.moves P hu hs
  obtain ⟨b,hb,hb'⟩ := hS a ha
  let v : V := ⟨b u,closed hb (self_mem A u)⟩
  have he : S (a (S.symm u)) = v.val := by rw [hb',S.apply_symm_apply]
  have hv : v ≠ 0 := fun e ↦ hn (S.injective
    (he.trans ((congrArg Subtype.val e).trans S.map_zero.symm)))
  have hp : P.p.val (a (S.symm u)) = a (S.symm u) := by
    exact (h.fixed_by_other (c := 1) P.p.property (P.fixes.trans (one_smul ℂ u).symm) hm).trans
      (one_smul ℂ _)
  obtain ⟨d,hd,hd'⟩ := hS P.p.val P.p.property
  have hdv : act u ⟨d,hd⟩ v = v := by
    apply Subtype.ext
    change d v.val = v.val
    rw [← he,← hd',hp]
  have hx (x : X) : S.symm ((f) v x) ∈ cyclic B u := by
    have hx' : P.p.val (S.symm ((f) v x)) = S.symm ((f) v x) := by
      apply S.injective
      rw [hd',S.apply_symm_apply,← h.left ⟨d,hd⟩,hdv]
    exact hx' ▸ h.project P hu (S.symm ((f) v x))
  let j := (S.symm.toLinearMap.comp ((f) v)).codRestrict (cyclic B u) hx
  have hj : Function.Injective j := fun x y e ↦ h.mul_injective P hu v hv
    (S.symm.injective (congrArg Subtype.val e))
  let e := LinearEquiv.ofBijective j ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩
  refine ⟨v,e.symm,fun x ↦ ?_⟩
  apply S.symm.injective
  rw [S.symm_apply_apply]
  exact (congrArg Subtype.val (e.apply_symm_apply x)).symm

#print axioms normalize_slice
end ClassicalFPP.SectionSeven.TwoRows
