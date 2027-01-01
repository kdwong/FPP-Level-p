import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPointInsertion
import AlgebraicFPP.IntegralSignaturePairs
import AlgebraicFPP.IntegralPairedSigns

/-! Independent real rotations and the action on the rectangular summand. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 480000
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




open CompactFactor SectionSeven.Axes OrthogonalAxes IntegralDatum
open Representation
local notation "j₀" => insertion P hθ f R.extendedBasis R.initialBasis


variable {P f}
namespace Actions
variable (d : Actions P f) (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal)
  (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
local notation "γ" => (CoordinateConjugation.complexification A).pointEquiv

include hθ K hr in
theorem first_real :
    RealMotions γ (pointRepresentation d.large) (pointRepresentation d.small)
      R.extendedBasis := by
  intro M he hd
  obtain ⟨k,⟨hk,_⟩,hp⟩ := lifted K (Function.Embedding.refl _) d.top d.bot
    (independent_planes P hθ f hr).1 M he hd
  exact ⟨K.complexPoints k,⟨complexificationConjugation_fixed_realPoint (K.point k).ofConv,hk⟩,hp⟩

include hθ K hr in
theorem second_real :
    RealMotions γ (pointRepresentation d.small) (pointRepresentation d.large)
      R.initialBasis := by
  intro M he hd
  obtain ⟨k,⟨hk,_⟩,hp⟩ := lifted K (Function.Embedding.refl _) d.bot d.top
    (independent_planes P hθ f hr).2 M he hd
  exact ⟨K.complexPoints k,⟨complexificationConjugation_fixed_realPoint (K.point k).ofConv,hk⟩,hp⟩

include ρP hc in
theorem equivariant (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (x : R.LargeSpace) (y : R.SmallSpace) :
    pointRepresentation P.adjoint k ((j₀) (x ⊗ₜ[ℂ] y)) =
      (j₀) (pointRepresentation d.large k x ⊗ₜ[ℂ] pointRepresentation d.small k y) := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  exact tensor_insertion P.adjoint d.large d.small ρP.separates hc (j₀)
    (insertion_lie P hθ f d.top d.bot) k x y

#print axioms first_real
#print axioms second_real
#print axioms equivariant
end Actions
end RowRotation
end ClassicalFPP.OrdinaryGrading
