import AlgebraicFPP.MatchedPositivity
import AlgebraicFPP.EqualMultiplicityLayer

/-! The entire matched isotypic component at equality of the multiplicities. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Abstract

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  {Q : GKCoordinates B l} (L : Q.Presentation) (X : HC.{0} R.pair) (Z : HC.{0} L.pair)
  (τ : LeviCompactType B) (σ : CompactType A₀)
  (b : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ)
  (h : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)

local notation "E" => toLinearMapl (L.action τ.action) Z.obj.compactAction
local notation "F" => toLinearMapl (R.action σ.action) X.obj.compactAction
local notation "U" => isotypic (L.action τ.action) Z.obj.compactAction
local notation "V" => isotypic (R.action σ.action) X.obj.compactAction


/-- Equality of the two compact multiplicities. -/
def EqualTypeMultiplicities : Prop :=
  Module.finrank ℂ ((L.action τ.action).IntertwiningMap Z.obj.compactAction) =
    Module.finrank ℂ ((R.action σ.action).IntertwiningMap X.obj.compactAction)

/-- The ambient isotypic component is contained in the selected
subspace. Every pair of multiplicity forms has the same inertia. -/
def FullLayerWithEqualIndices (I : Submodule ℂ X.obj.V) : Prop :=
  (V) ≤ I ∧ ∀ m n, IsMultiplicityForm (E) b m → IsMultiplicityForm (F) h n →
    inertia m ⊤ = inertia n ⊤

theorem fullLayerWithEqualIndices_of_nondegenerate (I : Submodule ℂ X.obj.V)
    (c : TypeMultiplicityInequalities R L X Z τ σ b h I)
    (hb : (b.domRestrict₁₂ (U) (U)).Nondegenerate)
    (hm : EqualTypeMultiplicities R L X Z τ σ) :
    FullLayerWithEqualIndices R L X Z τ σ b h I := by
  let := finite_compact_copies (P := Q) L τ.action Z
  let := finite_compact_copies (P := P.pairCoordinates) R σ.action X
  exact MultiplicityInequalities.eq_on_isotypic_of_equal_multiplicities c hb.2 hm

end Abstract

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive

/-- Equation (1) is sharp when the two multiplicities are equal. In
particular, every vector of the corresponding ambient isotypic
component is in the bottom layer. -/
theorem full_matched_layer_of_equal_multiplicities
    (W : HC.{0} J) (b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ)
    (hb : IsLeviForm C W.obj b) (τ : LeviCompactType B) (ξ : C.Weight)
    (ht : C.IsLeviHighestWeight τ ξ) (hd : C.compactDominant (ξ + C.noncompactShift))
    (Y : HC.{0} H) (σ : CompactType A₀)
    (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ) (I : Submodule ℂ Y.obj.V)
    (c : TypeMultiplicityInequalities (P := P) (Q := Q.leviPair) (R) (L) Y W τ σ b h I)
    (hm : EqualTypeMultiplicities (P := P) (Q := Q.leviPair) (R) (L) Y W τ σ) :
    FullLayerWithEqualIndices (P := P) (Q := Q.leviPair) (R) (L) Y W τ σ b h I :=
  fullLayerWithEqualIndices_of_nondegenerate (P := P) (Q := Q.leviPair)
    (R) (L) Y W τ σ b h I c (matched_levi_isotypic_nondegenerate C W b hb τ ξ ht hd) hm

end ClassicalFPP.ABPTV
