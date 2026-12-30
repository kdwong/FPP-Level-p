import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleProper
import AlgebraicFPP.ScalarCircleDeterminantTransfer
import AlgebraicFPP.Main

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV.ScalarCircle
variable {A₀ g₀ J l L : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [Group J] [LieRing l] [LieAlgebra ℝ l] [Group L]
  {M : HarishChandraPair J (ℂ ⊗[ℝ] l)} (j : L →* J)
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  {n : ℕ} [NeZero n] (E : DeterminantPair (ambient P ha) M n)
  (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))

/-- The first-level assertion on a scalar extension in the degrees
0 through n − 1. The constant term in the norm is suppressed, since
all the compact types of a fixed module have the same scalar degree. -/
def FirstLevelInDegrees : Prop :=
  ∀ (a : ℕ), a < n → ∀ (Y : HC.{0} M)
    (H : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ) (Λ : C.DominantRealParameter)
    (γ : Representation ℂ J D.noncompact),
    (∀ k t, γ (E.q (k,t)) = isotropyRepresentation (ambientPresentation P ha) D k) →
    Simple Y → HasDegree E.q a Y.obj →
    (letI : Module ℝ Y.obj.V := Module.restrictScalars ℝ ℂ Y.obj.V
     letI : IsScalarTower ℝ ℂ Y.obj.V := IsScalarTower.restrictScalars ℝ ℂ Y.obj.V
     IsHermitianHarishChandraModule M j Y.obj.compactAction Y.obj.lieAction H) →
    HasInfinitesimalCharacter Y.obj.lieAction
      (Λ.centralCharacter.comp (centerProjection E.p E.d a E.split.onto)) →
    ¬ HasProperRealization ha E a Y.obj → Λ.OutsideFPP →
    IndefiniteOn H (level (ambientPresentation P ha) D E.q a Y γ 0)

/-- Passing from the scalar extension to the determinant-one pair
preserves the conclusion of Theorem 1.1. In particular the hypothesis
on proper parabolics is imposed only on the original simple module. -/
theorem firstLevel_down
    (hu : ∀ c, star (E.det.det (j c) : ℂ) * (E.det.det (j c) : ℂ) = 1)
    (σ : J →* J) (hj : ∀ c, σ (j c) = j c)
    (he : ∀ k, σ (E.q (k,1)) = E.q ((ambientPresentation P ha).pointsEquiv.symm
      ((CoordinateConjugation.complexification A₀).point
        ((ambientPresentation P ha).pointsEquiv k)),1))
    (hs : ∀ t : ℂˣ, star (t : ℂ) * (t : ℂ) = 1 → σ (E.q (1,t)) = E.q (1,t))
    (hpr : ∀ x : l, ∃ x' : g₀, E.p (1 ⊗ₜ[ℝ] x) = 1 ⊗ₜ[ℝ] x')
    (hdr : ∀ x : l, star (E.d (1 ⊗ₜ[ℝ] x)) = -E.d (1 ⊗ₜ[ℝ] x))
    (h : FirstLevelInDegrees j ha E D C) : FirstLevelAssertion ha D C := by
  intro X H Λ hX hH hχ hno hout
  obtain ⟨γ,hγ,a,ha',Y,hY,e,hk,hl,hc,hf,ht⟩ :=
    firstLevel_of_determinant (Q := M) (ambientPresentation P ha) j E.q E.p E.d
      E.det D E.split.onto E.adj E.scalar E.tangent E.zero E.split.projected
      E.split.normalized hu σ hj he hs hpr hdr X hX H hH Λ.centralCharacter hχ
  have hneg := h a ha' Y (transport e H) Λ γ hγ hY (degree_of_extension E.q a e hk)
    hf hc (no_proper ha E a X hX hno Y.obj e hk hl) hout
  exact (ht 0).2.mp hneg

end ABPTV.ScalarCircle
end ClassicalFPP
