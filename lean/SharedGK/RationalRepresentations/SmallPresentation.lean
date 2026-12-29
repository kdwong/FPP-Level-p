import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmallHopf
import SharedGK.ParabolicPairs.InductionPairs
import ClassicalFPP.ProductAdjointAction

/-! # The compact subgroup on its given coordinate algebra -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section Change
variable {A : Type} {B g : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FiniteType ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- Rewriting a compact algebraic group's coordinates leaves its action on
the Lie algebra and its differential unchanged. -/
def viaEquiv (e : A ≃ₐc[ℂ] B) (P : GKCoordinates B g)
    (hr : IsLinearlyReductive.{u} B) (hi : Function.Injective P.inclusion)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hd : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
        coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
    (hc : LieAlgebra.center ℂ g = ⊥) : P.Presentation := by
  let f := e.symm.toBialgHom
  let q := e.toBialgHom
  let i := coordinateTangentMap f
  have hq : q.comp f = BialgHom.id ℂ B := DFunLike.ext _ _ e.apply_symm_apply
  have hf : f.comp q = BialgHom.id ℂ A := DFunLike.ext _ _ e.symm_apply_apply
  have hii : Function.Injective i := by
    refine Function.LeftInverse.injective (g := coordinateTangentMap q) ?_
    intro D
    change ((coordinateTangentMap q).comp (coordinateTangentMap f)) D = D
    rw [← coordinateTangentMap_comp, hf, coordinateTangentMap_id]
    rfl
  have his : Function.Surjective i := by
    intro D
    refine ⟨coordinateTangentMap q D, ?_⟩
    change ((coordinateTangentMap f).comp (coordinateTangentMap q)) D = D
    rw [← coordinateTangentMap_comp, hq, coordinateTangentMap_id]
    rfl
  let T : GKCoordinates A g :=
    ⟨P.inclusion.comp i, corestrictRationalComodule f.toCoalgHom P.adjoint⟩
  have hr' := reductive_small (reductive_subalgebra q e.injective hr)
  have hb' : EnvelopingCoaction.PreservesBracket T.adjoint :=
    corestrict_preserves_bracket P.adjoint hb f
  have hd' : letI := T.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
        coactComponent (tangentFunctional A D) x = ⁅T.inclusion D, x⁆ := by
    intro D x
    change LinearMap.tensorComponent (tangentFunctional A D)
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (P.adjoint.coact x)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← coordinateTangentMap_functional]
    exact hd _ x
  let H := of_pair T hr' (hi.comp hii) hb' hd' (T.inclusion_conjugateTangent hb' hd' hc)
  refine
    { K := Points A
      pair := H
      coord := e.symm
      tangent := i
      onto := his
      differential := fun D ↦ (coordinateTangentMap_functional f D).symm
      embedding := fun D ↦ rfl
      adjoint := ?_ }
  intro k
  apply LinearMap.ext
  intro x
  change atPoint (k.ofConv.comp f.toAlgHom) P.adjoint x =
    LinearMap.tensorComponent k.ofConv.toLinearMap
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (P.adjoint.coact x))
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

end Change

section Levi

universe a
variable {A₀ B : Type a} {g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B)

def leviGroupPresentation (hr : IsLinearlyReductive.{u} B) : Q.ambientPair.Presentation := by
  let q := Q.restriction.comp R.coord.symm.toBialgHom
  have hq : Function.Surjective q := Q.restriction_surjective.comp R.coord.symm.surjective
  letI := R.pair.group.finiteType
  exact viaEquiv (quotientEquiv q hq) Q.ambientPair hr (restricted_injective Q)
    Q.ambient_preservesBracket Q.ambient_adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g₀))

end Levi
end ClassicalFPP.ABPTV
