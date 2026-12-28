import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.OppositeInducedPrimitive
import ClassicalFPP.ParabolicLeviDerivedCharacter

noncomputable section

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The tangent vector corresponding to the compact grading represents
the original grading in the Levi Lie algebra. -/
theorem levi_inclusion_tangent_compactGrading :
    Q.leviPair.inclusion (C.tangent C.compactGrading) = Q.gradingInLevi := by
  apply Subtype.ext
  exact (C.tangent_eq C.compactGrading).trans
    ((C.include_eq C.compactGrading).symm.trans (congrArg Subtype.val C.grading_eq))

/-- An occurrence of a compact Levi type supplies a nonzero vector of
the prescribed weight for the compact Cartan inside the Levi. -/
theorem exists_leviWeightVector_of_occurs
    (Z : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) :
    ∃ v : Z.V, v ≠ 0 ∧ ∀ T : D.h,
      Z.action (LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact T)) v = ξ T • v := by
  letI := τ.action
  letI := Z.coaction
  obtain ⟨v, hv, hcart, _⟩ := hξ
  obtain ⟨F, hF⟩ := hocc
  have hinj := simple_hom_injective τ.action Z.coaction τ.simple.2 F hF
  refine ⟨F v, fun h ↦ hv (hinj (h.trans (map_zero F.toLinearMap).symm)), fun T ↦ ?_⟩
  let H := C.tangent T
  have hT : Q.leviPair.inclusion H = LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact T) :=
    Subtype.ext ((C.tangent_eq T).trans (C.include_eq T).symm)
  have e := differential_natural H F v
  change TauCeti.Comodule.coactComponent (tangentFunctional B H) (F v) =
    F (RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H v) at e
  have hd := LinearMap.congr_fun (Z.differential H) (F v)
  change Z.action (Q.leviPair.inclusion H) (F v) =
    TauCeti.Comodule.coactComponent (tangentFunctional B H) (F v) at hd
  rw [← hT, hd, e, hcart T, map_smul]

/-- An occurring compact Levi type identifies the scalar of the Levi
grading with the value of its highest weight on the compact grading. -/
theorem grading_scalar_eq_of_leviHighestWeight
    (Z : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (s : ℂ) (hs : ∀ v, Z.action Q.gradingInLevi v = s • v) :
    s = ξ C.compactGrading := by
  obtain ⟨v, hv, he⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hξ hocc
  have h := he C.compactGrading
  rw [C.grading_eq] at h
  change Z.action Q.gradingInLevi v = _ at h
  rw [hs] at h
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_right hv
  rw [sub_smul, h, sub_self]

/-- In every compact Cartan direction central in the Levi, an occurring
compact highest weight determines the scalar action on the whole module. -/
theorem leviCenter_action_of_occurringHighestWeight
    (Z : Representations.{u} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (T : D.h) (hT : Q.leviPair.inclusion (C.tangent T) ∈ Q.leviCenter) (y : Z.V) :
    Z.action (Q.leviPair.inclusion (C.tangent T)) y = ξ T • y := by
  let c : Q.leviCenter := ⟨Q.leviPair.inclusion (C.tangent T), hT⟩
  have hs := (Q.hasLeviInfinitesimalCharacter_restrictions Z lam hχ).2 c
  obtain ⟨x, hx, hξx⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hξ hocc
  have he : (c : Q.l) = LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact T) :=
    Subtype.ext ((C.tangent_eq T).trans (C.include_eq T).symm)
  have h : lam (Q.leviCenterCartanInclusion c) • x = ξ T • x :=
    (hs x).symm.trans (by rw [he]; exact hξx T)
  have hz : lam (Q.leviCenterCartanInclusion c) = ξ T := (smul_left_injective ℂ hx) h
  exact (hs y).trans (congrArg (fun k : ℂ ↦ k • y) hz)

/-- The grading of the determinant-normalized inducing module is the
original highest-weight value plus the determinant trace. -/
theorem normalizedLevi_grading_of_occurring_highestWeight
    (Z : Representations.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h)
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
