import SharedGK.Modules.Basic
import AlgebraicFPP.SpinProjectionImages
import AlgebraicFPP.PlaneMixedInputs

/-! Reduction of the strictly positive spin contents to the initial inducing data and the normalized ordinary operators. -/

noncomputable section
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


/-- For mixed parity the ordinary data are prescribed only for the selected
parameter and the cuts and planes that occur in the exceptional alternative. -/
def MixedProjectionInputs (α : Weight a) (β : Weight b) (X : HC.{0} ρP.pair)
    (μ : CompactType A₀) : Prop := by
  refine ∀ (he : ε = 0) (hd : δ = 1), ?_
  subst ε δ
  exact ∀ ψ, C.SelectedAtProjection X (ABPTV.theorem23 P) μ
    (spinRows (s.basis (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD)) α β)
    (realCoordinateWeightMap
      (s.basis (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD))
      (fun i ↦ contents α β 0 1 (.inl i))) ψ →
    let v := mixedValues (ε := 0) (δ := 1) (a := a) (b := b)
      (fun i ↦ ((s.fullBasis
        (signatureOriginalFullCartanDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD)).repr ψ i).re)
    ∀ (R : Cut α β) h, Exceptional (contents α β 0 1) v h →
      ∀ x, Parameters R v x → ∀ j, Selected R x h j →
        MixedPlaneInputs P hθ D Q C hD s K R X μ ψ x h j

def SpinOrdinaryInputs (α : Weight a) (β : Weight b) (X : HC.{0} ρP.pair)
    (μ : CompactType A₀) (Λ : Q.C.DominantRealParameter) : Prop :=
  if (∀ i, contents α β ε δ i = 0) ∨ (∃ i, contents α β ε δ i = 0) then SpinProjectionImages P hθ D Q C hD K s α β X μ Λ
  else MixedProjectionInputs P hθ D Q C hD K s α β X μ

variable {X : HC.{0} ρP.pair} {μ : CompactType A₀}

theorem spin_projection_of_ordinary
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm) (T : SpinTorus D (B₀))
    (hs : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (src : SpinOrdinaryInputs P hθ D Q C hD K s α β X μ Λ) :
    SpinProjectionImages P hθ D Q C hD K s α β X μ Λ := by
  unfold SpinOrdinaryInputs at src
  split at src
  · exact src
  next hn =>
    have ⟨ha,hz⟩ := not_or.mp hn
    unfold SpinProjectionImages
    dsimp only
    rw [if_neg ha,if_neg hz]
    intro ψ sel
    unfold ResidualInductions
    rw [if_neg hz]
    intro he hd
    subst ε δ
    intro R h gap x pr j hj
    exact series_of_mixed_inputs P hθ D Q C hD s K R hp hN T hpos hs ho hμ Λ hχ sel pr gap hj
      (src rfl rfl ψ sel R h gap x pr j hj)

#print axioms spin_projection_of_ordinary
end ClassicalFPP.SectionSeven
