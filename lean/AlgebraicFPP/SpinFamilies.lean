import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.OrientedBottom
import AlgebraicFPP.OrientedSelection
import AlgebraicFPP.OrientedWeights
import AlgebraicFPP.OrientedVectorRule
import AlgebraicFPP.OrientedChamber
import AlgebraicFPP.SpinResidual
import AlgebraicFPP.SpinReduction
import AlgebraicFPP.ChamberParameter
import ClassicalFPP.SectionSevenGenuineConclusion

/-! The genuine spin argument for arbitrary orientations. At a
proper grading the good-range input and induction in stages are
statements in the algebraic Harish–Chandra category. -/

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

/-- The ordinary principal series at the zero grading, or the
inducing families for the actual parabolic chosen at a nonzero
grading. In the second case the parameter of every factor is
read from the module selected by Theorem 2.3. -/
def SpinFamilies (order : ε ≤ δ) (hδ : δ ≤ 1)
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
        PositiveFactors (s.basis (basis₀)) X μ (ABPTV.theorem23 P) α β ε δ v ∧
        ResidualSeries (s.basis (basis₀)) X μ (ABPTV.theorem23 P) α β ε δ v

/-- Section 7 for a genuine representation, with the given
invariant form. The lowest weight may have a negative terminal
entry in either or both even-dimensional factors. -/
theorem indefinite_of_spinFamilies (Λ : Q.C.DominantRealParameter)
    (R : SpinTorus D (B₀)) (hg : R.Genuine X)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (families : SpinFamilies P hθ D Q C hD order hδ hpos hX hlow Λ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨s,α,β,hα,hβ,hμ⟩ := genuine_rows P hθ D Q C hD (order.trans hδ) hδ hpos R hg hlow.1
  let e := s.basis (basis₀)
  let h23 := ABPTV.theorem23 P
  have f := families s hα hβ hμ
  have rule := signed_spinVectorRule P hθ D hD s (order.trans hδ) hδ hpos C.ambientPoints C.ambientConnected
  have hr : RealRows e := s.real (signature_real_rows P hθ D hD)
  by_cases hz : ∀ i, contents α β ε δ i = 0
  · rw [if_pos hz] at f
    exact apply_whole (e := e) (X := X) (h23 := h23) hr rule hα hβ hμ hlow H hH
      (f.minimal C h23 (order.trans hδ) hδ hα hβ hz
        (oriented_shifted_chamber P hθ D hD C s hpos))
      (oriented_whole_motion P hθ D Q C hD s (order.trans hδ) hδ hα hβ hX H hH Λ hχ hz hout)
  rw [if_neg hz] at f
  obtain ⟨hdom,hgrade,hp,hr'⟩ := f
  let I := orientedSpinInput P hθ D Q C hD s (order.trans hδ) hδ hpos hα hβ hdom hgrade X μ hX hlow hμ
  obtain ⟨hm,he⟩ := ResidualSeries.inductions C hα hβ (order.trans hδ) hδ hr'
  exact apply_selected (e := e) (X := X) (h23 := h23) hr rule hα hβ hμ hlow H hH
    order hδ hp hm he (oriented_selected_constraints P hθ D Q C hD s I h23
      (order.trans hδ) hδ hα hβ hgrade H hH Λ hχ hgood hno hout)

end ClassicalFPP.SectionSeven
