import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedWeights
import AlgebraicFPP.OrthogonalHalfTurn
import AlgebraicFPP.SpinWeightDichotomy

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open ABPTV.InvariantDifferentials SectionSeven ClassicalLinearRealGroup

variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)


local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G


local notation "b₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

open Langlands.HarishChandra
local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

include C in
/-- Every occurring compact type has the integral row description
unless the entire irreducible module has the genuine central sign. -/
theorem integral_rows_or_genuine (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (R : SpinTorus D (b₀)) {X : HC.{0} ρP.pair} {μ : CompactType A₀}
    (hi : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) :
    (∃ s : PlaneSigns a b ε δ, ∃ α β, Antitone α ∧ Antitone β ∧
      D.IsHighestWeight μ (integralRows (s.basis (e₀)) α β)) ∨ R.Genuine X := by
  obtain ⟨χ,hχ⟩ := D.exists_highestWeight μ
  rcases R.integral_or_genuine C.ambientConnected
      (signature_half_turn P hθ D Q C hD hε hδ R) hi ho hχ with ⟨m,hm⟩ | hg
  · exact Or.inl (integral_rows_of_weight P hθ D Q C hD hε hδ hpos hχ m hm)
  · exact Or.inr hg

end ClassicalFPP.SectionSix
