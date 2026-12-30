import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.SpinBlockFamilies
import AlgebraicFPP.OrthogonalSignatureFactors

/-! The ordinary inducing series at zero content in the spin case. -/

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

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

open SectionFour CompactFactor

/-- The principal series for the entire group at zero grading,
or the residual orthogonal inducing factors otherwise. -/
def SpinOrdinaryFamilies (order : ε ≤ δ) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (Λ : Q.C.DominantRealParameter) : Prop :=
  ∀ (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
      (hμ : D.IsHighestWeight μ (spinRows (s.basis (basis₀)) α β)),
    if ∀ i, contents α β ε δ i = 0 then
      WholeSeries (s.basis (basis₀)) X μ α β ε δ (fun i ↦ ((s.fullBasis (basis₁)).repr Λ.val.val i).re)
    else
      ∃ (hdom : C.Dominant (fun _ ↦ True) (spinRows (s.basis (basis₀)) α β + (2 : ℂ) • D.rho))
        (hg : ∀ i, ((s.basis (basis₀)) i C.compactGrading).re = contents α β ε δ (.inl i)),
        let I := orientedSpinInput P hθ D Q C hD s (order.trans hδ) hδ hpos hα hβ hdom hg X μ hX hlow hμ
        let ψ := C.fineParameter I (ABPTV.theorem23 P)
        let v := fun i ↦ ((s.fullBasis (basis₁)).repr ψ i).re
        ResidualInductions (s.basis (basis₀)) X μ (ABPTV.theorem23 P) α β ε δ v


theorem SpinOrdinaryFamilies.blocks
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hu : UnitarySummandInputs)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hH : ABPTV.IsHermitian ρP X)
    (h : SpinOrdinaryFamilies P hθ D Q C hD order hδ hpos (X := X) (μ := μ) hX hlow Λ) :
    SpinBlockFamilies P hθ D Q C hD order hδ hpos (X := X) (μ := μ) hX hlow Λ := by
  intro s α β hα hβ hμ
  have hs := h s hα hβ hμ
  by_cases hz : ∀ i, contents α β ε δ i = 0
  · rw [if_pos hz] at hs ⊢
    exact hs
  rw [if_neg hz] at hs ⊢
  obtain ⟨hd,hg,hr⟩ := hs
  let I := orientedSpinInput P hθ D Q C hD s (order.trans hδ) hδ hpos hα hβ hd hg X μ hX hlow hμ
  refine ⟨hd,hg,?_,hr⟩
  exact spin_factors_of_inputs P hθ D Q C hD s I (ABPTV.theorem23 P)
    K hp hu Λ hχ (order.trans hδ) hδ hα hβ hpos rfl hH rfl hg

end ClassicalFPP.SectionSeven
