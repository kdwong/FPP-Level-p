import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalRefinedFullTrace
import AlgebraicFPP.OrthogonalLevelParameter
import AlgebraicFPP.PairedRealCoordinate
import AlgebraicFPP.UnitaryInducingCharacter

/-! The labelled inducing character at a refined positive interval. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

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
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

open SectionFour
variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q} {r : ℝ}

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid) (hm : R.Matches d r)
  {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation] (C' : BottomLayerCartan D Q')
  (ht : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)
  (hv : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C'.compactGrading).re =
      intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))


local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)
local notation "basis₂" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q' C' hD
local notation "e₂" => s.fullBasis (basis₂)

theorem refined_full_grading (hg : ∀ i, ((e₀) i C.compactGrading).re = intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i)) :
    ∀ i, ((e₁) i Q.grading).re = U.refinedFull i := by
  intro i
  rw [← C.grading_eq]
  cases i with
  | inl i =>
    rw [s.full_restrict (basis₁) (basis₀) C.includeCompact i
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading]
    rw [hg]
    cases i <;> rfl
  | inr i =>
    rw [s.full_extra (basis₁) C.includeCompact i
      (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading]
    rfl

include hα hβ hz hd hm ht hv in
theorem signature_refined_parameter (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (ψ : Dual ℂ Q.C.h) (ν : Dual ℂ Q'.C.h)
    (hs : ∀ T, (ν + Q'.rhoU) (C'.includeCompact T) = ψ (C.includeCompact T))
    (hr : ν ∈ Q'.C.rootSystem.rootSpan ℝ)
    (u : ℝ)
    (h : d.LabelledCharacter (fun j ↦ ((e₁).repr (ψ - Q.rhoU) (R.fullIndex j)).re + u)) :
    d.InducingCharacter u (fun j ↦ (e₂).repr ν (R.fullIndex j)) := by
  have he := oriented_full_roots P hθ D Q C hD s hε hδ
  have he' := oriented_full_roots P hθ D Q' C' hD s hε hδ
  have hc := U.rhoU_coordinate (R := R) (e₁) he
    (oriented_interval_grading P hθ D Q C hD s U ht) hε hδ hα hβ
  have hf := U.refined_rhoU hα hβ hz hd hm (e₂) he'
    (refined_full_grading P hθ D Q' C' hD s (R := R) U hv) hε hδ
  refine d.inducingCharacter_of_real u _ (fun i ↦
    paired_root_real_coordinate Q'.C.rootSystem (e₂) he' hr (R.fullIndex i)) _ h ?_
  intro f hb i
  have ht' := hs (planeAxes (e₀) (R.inclusion (f i)))
  rw [signature_parameter_axis P hθ D Q' C' hD s,
    signature_parameter_axis P hθ D Q C hD s] at ht'
  change (e₂).repr (ν + Q'.rhoU) (R.fullIndex (f i)) =
    (e₁).repr ψ (R.fullIndex (f i)) at ht'
  rw [map_add,Finsupp.add_apply,hf,hb] at ht'
  rw [map_sub,Finsupp.sub_apply,hc,← ht']
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
  ring

end ClassicalFPP.SectionSix
