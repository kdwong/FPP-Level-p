import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalImages
import AlgebraicFPP.PrincipalGroupedAt

/-! The ordinary induction theorems applied to associated minimal parabolics. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]


open CompactFactor SectionSeven.Axes Langlands.LinearAlgebraicGroups Langlands.HarishChandra
namespace SplitMatrices
open Grouped
variable [P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (F : SplitMatrices P r J) (a : Grade r)
    [pc : (splitLevi P (F.H a.val)).Presentation] {d : ℕ}
    (K : ABPTV.CompactRealization A) (C₀ : CartanEquivariant P)
    (E : CompactWeightData P) (n : ℂ)
    (U : SpinPlanes (r+d) r → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (G₁ : PlaneFlags P (splitLevi P (F.H a.val)) (Fin r → ℂ) r)
    (Z : Representations.{0} (splitLevi P (F.H a.val)))
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
local notation "Q" z:arg => splitLevi P (F.H z)
local notation "v" z:arg => rationalStabilizerRestriction P.adjoint (F.H z)

/-- At fixed associated flags, ordinary normalized integrals are
evaluated in rank one and factored through the zero induction.
The latter is a sum of simple tempered modules. The positive image
and the comparison of inducing data apply separately to each summand. -/
def PrincipalFactors : Prop :=
  ∃ L : F.ClosedIntegrals (G₁.seriesEvaluation Z), L.Rotations U ∧
    ∀ {x : Fin r → ℝ} {I : Finset (Fin r)}
      (hm : LineMotion d x I) (hy : ∀ i, 0 < a.val i) (hi : Function.Injective a.val)
      (ho : ∀ i j, x i < x j → a.val i < a.val j)
      [pQ : (Q (interiorParameter x I)).Presentation]
      (T : Grouped F (v (interiorParameter x I)) (1*n⁻¹) G₁
        (parameter 1 x) (parameter 1 (slope I)) (Q (interiorParameter x I)) (initial hy hi) x I),
    ∃ h : MixedFrame.ZeroCommutant (T.innerModule Z),
      T.OnFace Z K C₀ E d h (longAt hm hy hi ho L)

#print axioms PrincipalFactors
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
