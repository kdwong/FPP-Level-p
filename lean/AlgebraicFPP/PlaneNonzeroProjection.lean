import SharedGK.Modules.Basic
import AlgebraicFPP.SpinProjectionImages
import AlgebraicFPP.PlaneSeriesFromProjection

/-! Application of the ordinary correspondence and regular deformation to mixed parity. -/

noncomputable section
set_option Elab.async false
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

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

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]

open SectionFour CompactFactor CategoryTheory

variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P


variable {X : HC.{0} ρP.pair} {μ : CompactType A₀}

theorem spin_projection_without_zero
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm) (T : SpinTorus D (B₀))
    (hs : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (ha : ¬ ∀ i, SectionSeven.contents α β ε δ i = 0)
    (hz : ¬ ∃ i, SectionSeven.contents α β ε δ i = 0)
    (laws : PlaneInductionTheorems) :
    SpinProjectionImages P hθ D Q C hD K s α β X μ Λ := by
    unfold SpinProjectionImages
    dsimp only
    rw [if_neg ha,if_neg hz]
    intro ψ sel
    unfold ResidualInductions
    rw [if_neg hz]
    intro he hd
    subst ε δ
    intro R h gap x pr j hj
    have hv (w : FullIndex a b 0 1 → ℝ) : mixedValues w = w := by
      funext i
      rcases i with i|⟨i,_⟩
      · rfl
      · exact i.elim0
    rw [hv] at gap pr
    exact series_from_projection P hθ D Q C hD s K R hp hN T hpos hs ho hμ Λ hχ sel pr gap hj laws

#print axioms spin_projection_without_zero
end ClassicalFPP.SectionSeven
