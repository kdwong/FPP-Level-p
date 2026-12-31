import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveOrdered

/-! Naturality before the grouped positive comparison. -/
noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}

open SignedOrder
namespace TemperedStage.OtherOrder
variable {r : ℕ} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {a d u : Grade r} {t : Ray}
    {ev : ∀ s, (M s a).V →ₗ[ℂ] E}
    {N : TemperedStage (P := P) (fun s ↦ M s a) ev}
    (L : N.OtherOrder (M t d))
    {J : Representations.{0} P.pairCoordinates}
    {U : Representations.{0} N.M}
    (i : U ⟶ N.Z) (p : N.Z ⟶ U)


variable {B n : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing n] [LieAlgebra ℂ n]
    {Q : GKCoordinates B n} [pQ : Q.Presentation]
    (O : NormalizedData P.pairCoordinates Q)
    (I : NormalizedData Q N.M)
    (χ : PairCharacter O.parabolicData.parabolicPair)

open ClassicalFPP.SectionSeven.Orientation
local notation "inner" => I.parameterFunctor (zeroTwist I) pQ.preservesBracket
local notation "outer" => O.parameterFunctor χ P.preservesBracket
local notation "c₀" => (inner).obj N.Z
local notation "c₁" => (inner).obj U
local notation "evals" => O.StagedEvaluation I P.preservesBracket pQ.preservesBracket
  χ (zeroTwist I)


theorem both_restrictions {y : Fin r → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : Dominant y d)
    {he : ∀ X, (evals) X L.data L.χ} {f : M t d ⟶ M t u} {g₀ : M t d ⟶ M t a}
    (integral : L.Natural g₀ ∧ Nonempty (L.OppositeIntegral O I χ D y he f))
    (simple : ∀ (V : Representations.{0} N.M) (v : V ⟶ N.Z) (w : N.Z ⟶ V),
      V.IsIrreducible → v ≫ w = 𝟙 V → D.IsLowest (L.induction.obj V).coaction μ →
      ((inner).obj V).IsIrreducible) :
    ∀ (V : Representations.{0} N.M) (v : V ⟶ N.Z) (w : N.Z ⟶ V),
      V.IsIrreducible → v ≫ w = 𝟙 V → D.IsLowest (L.induction.obj V).coaction μ →
        L.Restricts v w g₀ ∧ L.PositiveRestriction v D f := by
  intro V v w hv hw hμ
  exact ⟨L.restrict_summand v w hw integral.1,
    L.positive_restriction v w O I χ hy hd hv hw (Classical.choice integral.2)
      (simple V v w hv hw hμ)⟩

#print axioms both_restrictions
end TemperedStage.OtherOrder
end ClassicalFPP.SectionSeven
