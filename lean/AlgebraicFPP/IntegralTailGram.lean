import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralCoveredMinimum
import AlgebraicFPP.FundamentalBorel
import ClassicalFPP.SectionSixOriginalCompactSites

/-! Coordinates on the retained compact Cartan, including a row of rank zero. -/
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
set_option maxHeartbeats 2110000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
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

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

theorem integral_tail_gram
    (hn : D.HasKillingNorm) (hr : P.AdjointDefinedOverReal)
    (hc : ∀ z : ℂ ⊗[ℝ] A₀, z*z=z → z=0 ∨ z=1)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, D.weightForm (e₀ i) (e₀ j) = if i = j then c else 0 := by
  rcases isEmpty_or_nonempty (Fin a ⊕ Fin b) with _|hi
  · exact ⟨1,one_pos,fun i ↦ isEmptyElim i⟩
  obtain ⟨i⟩ := hi
  have nz : ((E₀) i).val.val ≠ 0 := fun h ↦
    (E₀).ne_zero i (Subtype.ext (Subtype.ext h))
  letI : Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)) := ⟨⟨_,0,nz⟩⟩
  obtain ⟨_,Q',_,⟨C'⟩⟩ := D.fundamental_bottom hn hc hr
  letI : Q'.ambientPair.Presentation := ABPTV.leviGroupPresentation Q' C'.levi_isLinearlyReductive
  exact compact_gram_of_killing P hθ D hD C' hε hδ hn

#print axioms integral_tail_gram
end ClassicalFPP.SectionSeven
