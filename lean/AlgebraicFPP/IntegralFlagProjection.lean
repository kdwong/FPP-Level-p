import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagInsertion
import AlgebraicFPP.IntegralFlagRowActions
import AlgebraicFPP.IntegralFlagFrame

/-! The split-line normalization of the projection onto the rectangular summand. -/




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




open CompactFactor SectionSeven.Axes OrthogonalAxes IntegralDatum
open Representation
local notation "j₀" => insertion P hθ f R.extendedBasis R.initialBasis

theorem inserted_basis (i : R.Axis) :
    (j₀) (Pi.basisFun ℂ R.LargeAxis (.inl i) ⊗ₜ[ℂ] R.euclidean i) =
      LineAxes.realEntry P hθ f i := by
  rw [← R.extended, ← R.numbered i, insertion_apply]
  have e {V I : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
      (b : Basis I ℂ V) (j : I) : b.equivFun (b j) = Pi.basisFun ℂ _ j := by
    ext l
    simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]
  rw [e,e,LineAxes.realEntry,pairedBasis,Basis.tensorProduct_apply]

variable {P f}
namespace Actions
variable (d : Actions P f) (K : ABPTV.CompactRealization A)
  (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)

include ρP hc in
theorem project :
    ∃ r : IntertwiningMap ((pointRepresentation P.adjoint).comp K.complexPoints)
      ((d.first K).tprod (d.second K)), ∀ t, r ((j₀) t) = t := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  exact tensor_retraction _ _ _ K.complexPoints ρP.separates hc K.linearlyReductive
    (j₀) (insertion_injective P hθ f)
      (insertion_lie P hθ f d.top d.bot)

def defining (s : Fin R.f → G)
    (hs : ∀ i, s i = LineAxes.realEntry P hθ f (R.realAxis i))
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) :
    DefiningActions (R := R) K.complexPoints s P where
  large := d.first K
  small := pointRepresentation d.small
  orthogonal := d.small_form hθ K hc
  rectangle := (d.project hθ K hc).choose
  lines i := by
    rw [hs, ← inserted_basis]
    exact (d.project hθ K hc).choose_spec _

#print axioms defining
end Actions
end RowRotation
end ClassicalFPP.OrdinaryGrading
