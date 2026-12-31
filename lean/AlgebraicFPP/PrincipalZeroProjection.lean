import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalMinimum
import AlgebraicFPP.OrientedProjectedContents
import AlgebraicFPP.ShiftedHighestChamber
import AlgebraicFPP.OrientedWeights

/-! The projection hypothesis for the fine correspondence, with arbitrary terminal signs. -/
noncomputable section
set_option Elab.async false
open ClassicalFPP.OrthogonalReflection
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)


local notation "E₀" => Basis.ofEquivFun (coords)


open OrdinaryGrading SplitMatrices SignedOrder
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] {r : ℕ}
    (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
    (hc : ∀ t : ℂ ⊗[ℝ] A₀, t*t = t → t = 0 ∨ t = 1)
    (hN : D.HasKillingNorm) (hpos : D.positiveElement = signatureChosenPositiveElement
      (Fin ε) (Fin δ) P D hθ hD)
local notation "L" => ABPTV.inCoordinates ρP X


/-- The compact highest weight projects to zero in a positive system
in which its shift by the sum of the compact positive roots is dominant. -/
def AtZeroProjection (χ : Dual ℂ D.h) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic P B) (_ : Q.ambientPair.Presentation)
      (C : BottomLayerCartan D Q),
    C.Dominant (fun _ ↦ True) (χ + (2 : ℂ) • D.rho) ∧ C.IsLambdaA χ 0

include hP hc hN hpos in
theorem spin_at_zero [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (s : PlaneSigns a b ε δ) (hz : ∀ i, SectionSeven.contents (0 : Weight a) (0 : Weight b) ε δ i = 0)
    (hμ : D.IsHighestWeight μ (spinRows (s.basis (e₀)) 0 0)) :
    AtZeroProjection P D (spinRows (s.basis (e₀)) 0 0) := by
  obtain ⟨_,Q',_,⟨C'⟩⟩ := D.fundamental_bottom hN hc hP
  let : Q'.ambientPair.Presentation := ABPTV.leviGroupPresentation Q' C'.levi_isLinearlyReductive
  have hrw : RealRows (s.basis (e₀)) := s.real (signature_real_rows P hθ D hD)
  obtain ⟨B,_,_,Q₁,T,C₁,hdom⟩ :=
    C'.exists_dominant_shift hμ (real_shiftedRows (s.basis (e₀)) hrw C'
      (fun i ↦ (0 : Weight a) i) (fun j ↦ (0 : Weight b) j))
  let := T
  refine ⟨B,_,_,Q₁,T,C₁,hdom,?_⟩
  let α : Weight a := 0
  let β : Weight b := 0
  have hh := oriented_lemma61 P hθ D Q₁ C₁ hD s hε hδ hpos (spinRows (s.basis (e₀)) α β)
    (α := α) (β := β) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (1 / 2) (by norm_num) (fun i ↦ by simp only [spinRows, shiftedRows,
      realCoordinateWeightMap_coefficients,Sum.elim_inl,Int.cast_natCast])
    (fun i ↦ by simp only [spinRows, shiftedRows,
      realCoordinateWeightMap_coefficients,Sum.elim_inr,Int.cast_natCast]) hdom
  let v := Sum.elim (spinContent α β ε δ) (spinContent β α δ ε)
  change C₁.IsLambdaA _ (realCoordinateWeightMap _ v) at hh
  have hv : v = 0 := funext fun i ↦ hz (.inl i)
  rw [hv,map_zero] at hh
  exact hh

#print axioms spin_at_zero
end ClassicalFPP.SectionSeven
