import ClassicalFPP.SectionFourTrivialRelativeCompactSpan
import ClassicalFPP.SectionFourTrivialWallPointSeparation
import ClassicalFPP.FullTangentRationalGKModule
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.SectionFourCompactMatrixCovariance

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv Representation
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem compactIntertwiner_differential_of_separation
    {A B g U : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup U] [Module ℂ U]
    {L : GKCoordinates B g} [L.Presentation] (r : A →ₐc[ℂ] B) (hB : AlgebraicPointsSeparate B)
    (V : Representations L) (c : TauCeti.Comodule ℂ A U)
    (F : Representation.IntertwiningMap ((pointRepresentation c).comp (BialgHom.mapDomain r))
      (pointRepresentation V.coaction))
    (D : AlgebraicGroupLieAlgebra ℂ B) (u : U) :
    V.action (L.inclusion D) (F u) =
      F (LinearMap.tensorComponent (tangentFunctional A (coordinateTangentMap r D)) (c.coact u)) := by
  let c₀ := corestrictRationalComodule r.toCoalgHom c
  letI := c₀
  letI := V.coaction
  have hF (a : B →ₐ[ℂ] ℂ) (z : U) : F (atPoint a c₀ z) = atPoint a V.coaction (F z) := by
    rw [pairCoordinate_corestrict_atPoint]
    exact F.isIntertwining _ _ (toConv a) z
  let f : Hom ℂ B U V.V := ⟨F.toLinearMap, colinear_of_algebraicPoints hB F.toLinearMap hF⟩
  have h := differential_natural D f u
  change LinearMap.tensorComponent (tangentFunctional B D) (V.coact (F u)) =
    F (LinearMap.tensorComponent (tangentFunctional B D)
      (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (c.coact u))) at h
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← coordinateTangentMap_functional r D] at h
  exact (LinearMap.congr_fun (V.differential D) (F u)).trans h

variable {n : ℕ} (y : Fin n → ℝ)

local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- Compact equivariance on the actual wall group implies equivariance
for its compact tangent Lie algebra. The action on the ambient compact
type uses the same inclusion of the wall group. -/
theorem lemma47WallCompactIntertwiner_differential
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (V : Representations (L y))
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) U)
    (F : Representation.IntertwiningMap ((pointRepresentation c).comp (BialgHom.mapDomain (r y)))
      (pointRepresentation V.coaction))
    (D : AlgebraicGroupLieAlgebra ℂ (B y)) (u : U) :
    V.action ((L y).inclusion D) (F u) =
      F (LinearMap.tensorComponent (tangentFunctional _ (coordinateTangentMap (r y) D))
        (c.coact u)) :=
  compactIntertwiner_differential_of_separation («L» := L y) (r y)
    (lemma47WallCompactAlgebraicPointsSeparate y) V c F D u

set_option maxHeartbeats 450000 in
/-- Differentiating the same compact comparison after a change of frame
identifies the wall action with the matrix action in that frame. -/
theorem lemma47WallFramedIntertwiner_differential
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (V : Representations (L y))
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) U)
    (F : Representation.IntertwiningMap ((pointRepresentation c).comp (BialgHom.mapDomain (r y)))
      (pointRepresentation V.coaction))
    (D : AlgebraicGroupLieAlgebra ℂ (B y))
    (Q : Matrix.GeneralLinearGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hD : originalNativeCompactLieEquiv n
      ((originalCompactTangentEquiv n).symm (coordinateTangentMap (r y) D)) =
        Q.val * M * (Q⁻¹).val) (u : U) :
    let v (u : U) := F (atPoint (lemma47NativePointOfMatrix n Q).ofConv c u)
    V.action ((L y).inclusion D) (v u) = v (originalCompactMatrixAction n c M u) := by
  intro v
  let Q₀ := lemma47NativePointOfMatrix n Q
  let E := originalCompactTangentEquiv n
  let E₀ := originalNativeCompactLieEquiv n
  let X := coordinateTangentMap (r y) D
  have he (u : U) : originalCompactMatrixAction n c (E₀ (E.symm X)) u =
      LinearMap.tensorComponent (tangentFunctional _ X) (c.coact u) := by
    change LinearMap.tensorComponent
      (tangentFunctional _ (E (E₀.symm (E₀ (E.symm X))))) (c.coact u) = _
    have hX : E (E₀.symm (E₀ (E.symm X))) = X :=
      (congrArg (fun z ↦ E z) (E₀.symm_apply_apply (E.symm X))).trans (E.apply_symm_apply X)
    exact congrArg (fun T ↦ LinearMap.tensorComponent (tangentFunctional _ T) (c.coact u)) hX
  change V.action ((L y).inclusion D) (F (atPoint Q₀.ofConv c u)) =
    F (atPoint Q₀.ofConv c (originalCompactMatrixAction n c M u))
  have hM := congrArg (fun T ↦ originalCompactMatrixAction n c T (atPoint Q₀.ofConv c u)) hD
  exact (lemma47WallCompactIntertwiner_differential y V c F D _).trans <|
    congrArg (fun z ↦ F z) <|
      (he _).symm.trans <| hM.trans (originalCompactMatrixAction_conjugate_atPoint n c Q M u)

end ClassicalFPP.SectionFour
