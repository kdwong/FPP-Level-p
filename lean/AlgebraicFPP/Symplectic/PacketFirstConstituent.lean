import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.InducedFirstConstituent
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence

/-! The first factor of the selected packet for nested parabolic induction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ B₀ B B₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P B₀} [R.ambientPair.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

open SectionThree Representations RationalComodule
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing l] [LieAlgebra ℂ l] {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]
  {Γ : PairConjugation Q.leviPair} {γ : PairConjugation P₁.pairCoordinates}
  {Δ : PairConjugation S}
  {Z : Representations.{0} Q.leviPair} {Y : Representations.{0} P₁.pairCoordinates}
  {W : Representations.{0} S}

/-- For a relative packet subquotient the first factor is a constituent
of induction on the first summand. The nonzero map on inducing modules
intertwines the Levi action along the prescribed inclusion. -/
theorem first_constituent_of_packet
    {D : CompactWeightData P} {T : BottomLayerCartan D Q} {ν : T.Weight}
    {N : NestedNormalizedParabolicData R Q}
    {V : Representations.{0} R.leviPair} (hs : RelativePacketSubquotient N T ν V Z)
    (L : LeviProductPresentation Γ γ Δ Z Y W)
    (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₁))
    (hc : ∀ x : ℂ ⊗[ℝ] A₁, x * x = x → x = 0 ∨ x = 1)
    (hY : Y.IsIrreducible) (hn : Nontrivial Z.V)
    {i : U.l →ₗ⁅ℂ⁆ R.l}
    (φ : ((ℂ ⊗[ℝ] g₁) × l) ≃ₗ⁅ℂ⁆ Q.l) (he : L.lie = φ)
    (induce : InducesOnFactor N U i (fun x ↦ φ (x,0)))
    (hV : V.IsHarishChandra) (hi : V.IsIrreducible) :
    ∃ M : Representations.{0} U.leviPair, M.IsHarishChandra ∧ M.IsIrreducible ∧
      (∃ f : V.V →ₗ[ℂ] M.V, f ≠ 0 ∧
        ∀ x v, f (V.action (i x) v) = M.action x (f v)) ∧
      IsSubquotient Y (U.rightCohomologicalInduction U.degree M) :=
  first_constituent_of_induction (A := A) (S := S) (P₁ := P₁) (Q := Q) (R := R)
    (N := N) (U := U) (i := i) L hp hc hY hn φ he induce V hV hi hs.1

end ClassicalFPP.SectionFour
