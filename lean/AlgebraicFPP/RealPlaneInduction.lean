import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneFrame
import AlgebraicFPP.RealOrdinaryRestriction
import AlgebraicFPP.RestrictedStandardPlanes

/-! Full standard induction for a flag of planes and its restriction to
the positive component. The degree one pair is allowed in every position. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
variable {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Matrices

open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

open Rows
variable {J l : Type} [Group J] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair J l}


open SectionFour.RealPlane Langlands.LinearAlgebraicGroups
variable {M : Matrices D (m+1) false} {C : ReflectionPair R.pair Q}
  {Y : GK.{0} Q} {v : Fin (m+1) → ℝ} {ℓ : Fin (m+1) → ℕ}
  {B u : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing u] [LieAlgebra ℂ u]
  {L : GKCoordinates B u} [U : L.Presentation]

/-- A full ordinary module on the plane flag. The compact group in
the compact picture is the full group, and the differential is
normalized by the full adjoint trace. The remaining coordinates
specify the flag after removing the scalar direction. -/
structure FullPlaneFlag [FiniteDimensional ℂ l] (M : Matrices D (m+1) false)
    (C : ReflectionPair R.pair Q) (Y : GK.{0} Q) (ℓ : Fin (m+1) → ℕ)
    (v : Fin (m+1) → ℝ) (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L) where
  frame : PlaneFrame C m
  plane : Fin (m+1) → u →ₗ⁅ℂ⁆ planeLie
  compact : Fin (m+1) → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B
  tangent : D.h → AlgebraicGroupLieAlgebra ℂ B
  torus (H) : (N.parabolicData.parabolicPair.inclusion (tangent H)).val = H.val.val
  axes (H i) : plane i (L.inclusion (tangent H)) = M.q H i • planeH
  span : N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤
  intersection : N.IntersectionPoints C frame.j (PlaneProduct.points compact)
  coefficient : DiscretePlaneTensorRealization Z ℓ plane compact 1
  action : Representation ℂ (PlaneProduct m) Z.V
  tensor : PlaneProduct.OnPlanes coefficient action
  neutral : ∑ i, v i = 0
  trivial : (χ.value : B) = 1
  parameter (X : N.parabolicData.parabolic) :
    ∃ x, C.p x = X.val ∧ χ.differential X = ∑ i, (v i : ℂ) * frame.traces i x
  eval : Y.V →ₗ[ℂ] Z.V
  picture : CompactPicture frame.j action Y eval
  differential : N.FullEvaluationLaw Z C v frame.traces eval

/-- Full, positive-scalar-neutral, ordinary induction from discrete and
limit planes. No splitting or restriction of the standard module occurs
in this condition. -/
def FullPlaneInduction (M : Matrices D (m+1) false) (C : ReflectionPair R.pair Q)
    (Std : Multiset (ℕ × ℝ) → GK.{0} Q → Prop) : Prop :=
  ∀ (ℓ : Fin (m+1) → ℕ), (∀ i, 0 < ℓ i) → ∀ (v : Fin (m+1) → ℝ) (Y : GK.{0} Q),
    Std (planeBlockParameters ℓ v) Y →
    ∃ (_ : FiniteDimensional ℂ l) (B u : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (_ : LieRing u) (_ : LieAlgebra ℂ u) (L : GKCoordinates B u) (_ : L.Presentation)
      (N : NormalizedData P.pairCoordinates L) (χ : PairCharacter N.parabolicData.parabolicPair)
      (Z : Representations.{0} L), Nonempty (FullPlaneFlag (R := R) M C Y ℓ v N χ Z)

namespace FullPlaneFlag
variable [FiniteDimensional ℂ l] {N : NormalizedData P.pairCoordinates L}
    {χ : PairCharacter N.parabolicData.parabolicPair} {Z : Representations.{0} L}
    (F : FullPlaneFlag (R := R) M C Y ℓ v N χ Z)

/-- At every exponent, restriction gives an isomorphism on the
standard modules, before choosing either orientation. -/
theorem restriction_iso :
    ∃ a : Representation.IntertwiningMap
      ((N.parameterFunctor χ P.preservesBracket).obj Z).compactAction
      (Y.compactAction.comp C.i), Function.Bijective a ∧
      (∀ x w, a (((N.parameterFunctor χ P.preservesBracket).obj Z).lieAction (C.p x) w) =
        Y.lieAction x (a w)) ∧
      ∀ w, F.eval (a w) = N.parameterEvaluation P.preservesBracket χ Z w := by
  have hl := N.restricted_evaluation_law χ Z C v F.frame.traces F.eval
    F.frame.scalar_central F.neutral F.frame.equal_scalar_traces F.parameter F.differential
  have hz := N.trivial_scalar_action χ Z C F.eval F.frame.scalar_stable F.picture.separates hl
  exact N.ordinary_restriction_iso χ Z P.preservesBracket C F.frame.j F.action
    (PlaneProduct.points F.compact) F.trivial F.span
    (PlaneProduct.negative C.cosets F.frame.j F.frame.determinant_product)
    F.intersection (PlaneProduct.OnPlanes.at_point F.coefficient F.action F.tensor)
    F.eval F.picture hz hl

include F in
theorem series : M.PairedStandardSeries (R := R) ℓ C Y := by
  have hd := PlaneProduct.determinant_one C.cosets F.frame.j F.compact U.separates
    F.frame.determinant_product (fun b ↦ by
      obtain ⟨k,hk⟩ := R.point_surjective (b.comp N.parabolicData.compact.coordinate.toAlgHom)
      exact ⟨k,(F.intersection _ k).mpr ⟨b,rfl,hk.symm⟩⟩)
  obtain ⟨a,ha,hl,_⟩ := F.restriction_iso
  let S := (N.parameterFunctor χ P.preservesBracket).obj Z
  exact ⟨S,.inr ⟨B,u,_,_,_,_,L,U,N,χ,Z,F.plane,F.compact,1,F.tangent,⟨F.coefficient⟩,
    F.trivial,hd,F.torus,F.axes,F.span,S,𝟙 S,𝟙 S,inferInstance,inferInstance⟩,
    a,ha.surjective,hl⟩

end FullPlaneFlag

theorem FullPlaneInduction.restriction {Std : Multiset (ℕ × ℝ) → GK.{0} Q → Prop}
    (h : M.FullPlaneInduction (R := R) C Std) : M.PlaneRestrictionFormula (R := R) C Std := by
  intro ℓ hℓ v Y hY
  obtain ⟨hd,B,u,hB,hB',hu,hu',L,U,N,χ,Z,⟨F⟩⟩ := h ℓ hℓ v Y hY
  exact F.series

#print axioms FullPlaneFlag.restriction_iso
#print axioms FullPlaneInduction.restriction
end Matrices
end TypeBD
end ClassicalFPP.SectionNine
