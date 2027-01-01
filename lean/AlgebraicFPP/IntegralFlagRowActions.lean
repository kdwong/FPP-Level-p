import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagIndependent
import AlgebraicFPP.IntegralFlagInvariantForms
import AlgebraicFPP.IntegralFlagNumberedBases
import ClassicalFPP.SectionSixRationalAction

/-! The compact actions on the numbered rows of a retained integral block. -/



noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 295000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups


variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)



structure Actions where
  large : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) R.LargeSpace
  small : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) R.SmallSpace
  top : MatrixOn large R.extendedBasis (largeMatrix P f)
  bot : MatrixOn small R.initialBasis (smallMatrix P f)

include hθ in
theorem has_actions (hp : HasSignatureAction P) (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) :
    Nonempty (Actions P f) := by
  obtain ⟨u,v,hu,hv⟩ := both_rows P hθ f hp hc R.extendedBasis R.initialBasis
  exact ⟨⟨u,v,hu,hv⟩⟩

variable {P f}
namespace Actions

variable (d : Actions P f) (K : ABPTV.CompactRealization A)

abbrev first : Representation ℂ K.K R.LargeSpace :=
  (pointRepresentation d.large).comp K.complexPoints
abbrev second : Representation ℂ K.K R.SmallSpace :=
  (pointRepresentation d.small).comp K.complexPoints

def firstAction : RationalAction K.complexPoints (d.first K) :=
  ⟨d.large,fun _ ↦ rfl⟩
def secondAction : RationalAction K.complexPoints (d.second K) :=
  ⟨d.small,fun _ ↦ rfl⟩

variable (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
include hθ hc ρP in
theorem large_form : Nonempty (OrthogonalForm (d.first K)) := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  apply orthogonal_action ρP.separates hc d.top _ K.complexPoints
  intro t
  exact congrArg (fun B : Matrix (Idx) (Idx) ℂ ↦
    B.submatrix (fun i : Fin (R.c+R.d) ↦ f.axis (.inl i)) (fun i : Fin (R.c+R.d) ↦ f.axis (.inl i)))
    (signatureRealCompactMatrix_properties P hθ t).1

include hθ hc ρP in
theorem small_form (k : K.K) (x y : R.SmallSpace) :
    R.smallForm (d.second K k x) (d.second K k y) = R.smallForm x y := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  apply invariant_of_orthonormal ρP.separates hc d.bot _ _ R.initial_form (K.complexPoints k)
  intro t
  exact congrArg (fun B : Matrix (Idx) (Idx) ℂ ↦
    B.submatrix (fun i : Fin R.c ↦ f.axis (.inr i)) (fun i : Fin R.c ↦ f.axis (.inr i)))
    (signatureRealCompactMatrix_properties P hθ t).1

#print axioms small_form
end Actions
end RowRotation
end ClassicalFPP.OrdinaryGrading
