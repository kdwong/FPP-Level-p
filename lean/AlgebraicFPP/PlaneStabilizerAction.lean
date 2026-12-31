import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitMatrices
import AlgebraicFPP.PlaneOtherExchange
import ClassicalFPP.SectionSevenTwists

/-! The compact tangent algebra and the adjoint action of the whole stabilizer. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" H:arg => SRV.elementCentralizer H
local notation "M" H:arg => splitLevi P H
local notation "B" H:arg => rationalStabilizerCoordinate P.adjoint H
local notation "u" H:arg => rationalStabilizerRestriction P.adjoint H

theorem compact_stable_value {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
    (v : (C) →ₐc[ℂ] B') (W : LieSubalgebra ℂ (G)) (L : GKCoordinates B' W)
    (he : W.incl.toLinearMap.rTensor B' ∘ₗ L.adjoint.coact =
      (compactPair P v).adjoint.coact ∘ₗ W.incl.toLinearMap)
    (k : B' →ₐ[ℂ] ℂ) (X : W) :
    (atPoint k L.adjoint X).val = atPoint (k.comp v.toAlgHom) P.adjoint X.val := by
  have h := atPoint_natural k (c := L.adjoint) (d := (compactPair P v).adjoint)
    W.incl.toLinearMap he X
  refine h.symm.trans ?_
  change LinearMap.tensorComponent k.toLinearMap
    (TensorProduct.map LinearMap.id v.toCoalgHom.toLinearMap (P.adjoint.coact X.val)) = _
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
  rfl

theorem value_at_stabilizer (H : G) (k : (B H) →ₐ[ℂ] ℂ) (X : Z H) :
    (atPoint k (M H).adjoint X).val = atPoint (k.comp (u H).toAlgHom) P.adjoint X.val :=
  compact_stable_value (P := P) (u H) (Z H) (M H)
    (levi_adjoint P (u H) H (stabilizer_separates P H) (stabilizer_fixes P H)) k X

theorem tangent_at_stabilizer (H : G) (X : Z H) :
    X ∈ (M H).inclusion.range ↔ X.val ∈ P.k := by
  constructor
  · rintro ⟨D,rfl⟩
    rw [←show P.inclusion.range = P.k from P.range_eq_fixed]
    exact ⟨coordinateTangentMap (u H) D,rfl⟩
  intro h
  obtain ⟨D,hD⟩ := stabilizer_tangent P H ⟨X.val,h⟩ X.property
  exact ⟨D,Subtype.ext hD⟩

variable [P.pairCoordinates.Presentation]

theorem cartan_preserves_compact (h : CartanEquivariant P)
    (k : (C) →ₐ[ℂ] ℂ) (X : G) (hx : X ∈ P.k) : atPoint k P.adjoint X ∈ P.k := by
  rw [cartan_compact_iff_complexTheta_fixed] at hx ⊢
  exact (atPoint_natural k (c := P.adjoint) (d := P.adjoint)
    (complexificationLieEquiv P.theta).toLieHom.toLinearMap h X).symm.trans (congrArg (atPoint k P.adjoint) hx)

#print axioms value_at_stabilizer
#print axioms tangent_at_stabilizer
#print axioms cartan_preserves_compact
end ClassicalFPP.OrdinaryGrading
