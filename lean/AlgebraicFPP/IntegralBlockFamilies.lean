import AlgebraicFPP.EvenRows
import AlgebraicFPP.IntegralFamilies
import AlgebraicFPP.IntegralBlockSeries

/-! The inducing families stated at the complete unitary blocks of
the integral orthogonal parameter. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

/-- Family identifications in the order required by the
retained group. There is no ordering condition on the two
original rows. -/
def IntegralBlockFamilies (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (Λ : Q.C.DominantRealParameter) : Prop :=
  ∀ (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
      (hμ : D.IsHighestWeight μ (integralRows (s.basis (basis₀)) α β)),
    let F := integral_cartan P hθ D Q C hD s hε hδ hpos hα hβ
    if h : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε then
      F.BlockSeries hβ h hX hlow hμ Λ
    else
      F.swap.BlockSeries hα (le_of_not_ge h) hX hlow
        (by rw [swap_integralRows]; exact hμ) Λ

/-- The signed ordinary induction and the unitary blocks determine
the parameters of all columns in Proposition 6.4. -/
theorem IntegralBlockFamilies.families
    {Λ : Q.C.DominantRealParameter}
    (h : IntegralBlockFamilies P hθ D Q C hD hε hδ hpos (X := X) (μ := μ) hX hlow Λ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    IntegralFamilies P hθ D Q C hD hε hδ hpos (X := X) (μ := μ) hX hlow := by
  intro s α β hα hβ hμ
  let F := integral_cartan P hθ D Q C hD s hε hδ hpos hα hβ
  have hs := h s hα hβ hμ
  dsimp only at hs ⊢
  by_cases hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε
  · rw [dif_pos hd] at hs ⊢
    exact F.series_of_blocks hα hβ hε hδ hd hX hlow hμ Λ
      (even_first P hθ D Q C hD s hα hβ) H hH hχ hs
  rw [dif_neg hd] at hs ⊢
  have hm : D.IsHighestWeight μ (integralRows (swapRows (s.basis (basis₀))) β α) := by
    rw [swap_integralRows]
    exact hμ
  exact F.swap.series_of_blocks hβ hα hδ hε (le_of_not_ge hd) hX hlow hm Λ
    (even_second P hθ D Q C hD s hα hβ) H hH hχ hs

end ClassicalFPP.SectionSix
