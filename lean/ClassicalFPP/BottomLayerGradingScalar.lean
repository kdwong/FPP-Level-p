import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.OppositeInducedPrimitive

noncomputable section

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The tangent vector corresponding to the compact grading represents
the original grading in the Levi Lie algebra. -/
theorem levi_inclusion_tangent_compactGrading :
    Q.leviPair.inclusion (C.tangent C.compactGrading) = Q.gradingInLevi := by
  apply Subtype.ext
  exact (C.tangent_eq C.compactGrading).trans
    ((C.include_eq C.compactGrading).symm.trans (congrArg Subtype.val C.grading_eq))

/-- An occurring compact Levi type identifies the scalar of the Levi
grading with the value of its highest weight on the compact grading. -/
theorem grading_scalar_eq_of_leviHighestWeight
    (Z : PairModule.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (s : ℂ) (hs : ∀ v, Z.action Q.gradingInLevi v = s • v) :
    s = ξ C.compactGrading := by
  let _ := τ.action
  let _ := Z.coaction
  obtain ⟨v, hv, hcart, _⟩ := hξ
  obtain ⟨F, hF⟩ := hocc
  have hinj := simple_hom_injective τ.action Z.coaction τ.simple.2 F hF
  have hFv : F v ≠ 0 := fun h ↦ hv (hinj (h.trans (map_zero F.toLinearMap).symm))
  let H := C.tangent C.compactGrading
  have e := differential_natural H F v
  change TauCeti.Comodule.coactComponent (tangentFunctional B H) (F v) =
    F (RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H v) at e
  have e' := LinearMap.congr_fun (Z.differential H) (F v)
  have h := e.symm.trans e'.symm
  change F (RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H v) =
    Z.action (Q.leviPair.inclusion H) (F v) at h
  have ht : Q.leviPair.inclusion H = Q.gradingInLevi := C.levi_inclusion_tangent_compactGrading
  have hcart' : RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H v =
      ξ C.compactGrading • v := hcart C.compactGrading
  rw [ht, hs, hcart', map_smul] at h
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_right hFv
  rw [sub_smul, h, sub_self]

/-- The grading of the determinant-normalized inducing module is the
original highest-weight value plus the determinant trace. -/
theorem normalizedLevi_grading_of_occurring_highestWeight
    (Z : PairModule.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) (v : Z.V) :
    (Q.normalizedLevi Z).action Q.gradingInLevi v =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • v := by
  obtain ⟨p, hp, hcentral⟩ := hχ
  obtain ⟨s, hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hcentral
  have he := C.grading_scalar_eq_of_leviHighestWeight Z τ ξ hξ hocc s hs
  change Q.leviDeterminantTwist Z.action Q.gradingInLevi v = _
  rw [Q.leviDeterminantTwist_apply, hs, he, add_smul]
  rfl

end ClassicalFPP.BottomLayerCartan
