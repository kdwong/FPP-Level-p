import ClassicalFPP.PairHermitianDualFunctor
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Invariant Hermitian forms on conjugate Harish–Chandra modules. -/

noncomputable section
open WithConv ClassicalFPP.RationalComodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
universe u

private def conjugateFlip {V : Type u} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    ConjugateSpace V →ₗ⋆[ℂ] ConjugateSpace V →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun y := b y.val x.val
      map_add' y z := by
        change b (y.val + z.val) x.val = _
        rw [map_add, LinearMap.add_apply]
      map_smul' c y := by
        change b (conj c • y.val) x.val = c • b y.val x.val
        rw [map_smulₛₗ, LinearMap.smul_apply, Complex.conj_conj] }
  map_add' x y := LinearMap.ext fun z ↦ (b z.val).map_add x.val y.val
  map_smul' c x := LinearMap.ext fun z ↦ (b z.val).map_smul (conj c) x.val

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {γ : PairConjugation P}
  {X : Representations.{u} P} (H : X.InvariantHermitianForm γ) (hB : AlgebraicPointsSeparate B)
local notation "e" => ConjugateSpace.of X.V

/-- The conjugate module carries the same diagonal values as the original module. -/
def InvariantHermitianForm.onConjugate :
    (X.conjugateModule γ hB).InvariantHermitianForm γ where
  toForm := conjugateFlip H.toForm
  hermitian := ⟨fun v w ↦ H.hermitian.eq ((e).symm w) ((e).symm v)⟩
  lieInvariant x v w := by
    obtain ⟨v, rfl⟩ := (e).surjective v
    obtain ⟨w, rfl⟩ := (e).surjective w
    rw [conjugateModule_action_apply, conjugateModule_action_apply, γ.involutive x]
    change H.toForm w (X.action (γ.lie x) v) = H.toForm (-X.action x w) v
    rw [map_neg, LinearMap.neg_apply, H.lieInvariant, map_neg, neg_neg]
  compactInvariant k v w := by
    obtain ⟨v, rfl⟩ := (e).surjective v
    obtain ⟨w, rfl⟩ := (e).surjective w
    rw [conjugateModule_coaction]
    have a := conjugateCoaction_atPoint γ.coordinate X.coaction hB (γ.coordinate.point k) v
    rw [γ.coordinate.point_involutive k] at a
    exact (congrArg₂ (fun v w : ConjugateSpace X.V ↦ conjugateFlip H.toForm v w)
      a (conjugateCoaction_atPoint γ.coordinate X.coaction hB k w)).trans
        (H.compactInvariant k w v)

theorem InvariantHermitianForm.onConjugate_apply (v w : X.V) :
    (H.onConjugate hB).toForm ((e) v) ((e) w) = H.toForm w v := rfl

theorem InvariantHermitianForm.onConjugate_nondegenerate (hH : H.toForm.Nondegenerate) :
    (H.onConjugate hB).toForm.Nondegenerate := by
  constructor
  · intro v hv
    obtain ⟨v, rfl⟩ := (e).surjective v
    have h : v = 0 := hH.2 v (fun w ↦ hv ((e) w))
    exact (congrArg (ConjugateSpace.of X.V) h).trans (map_zero (ConjugateSpace.of X.V))
  intro v hv
  obtain ⟨v, rfl⟩ := (e).surjective v
  have h : v = 0 := hH.1 v (fun w ↦ hv ((e) w))
  exact (congrArg (ConjugateSpace.of X.V) h).trans (map_zero (ConjugateSpace.of X.V))

end ClassicalFPP.Representations
