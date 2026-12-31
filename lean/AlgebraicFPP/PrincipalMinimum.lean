import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalOrigin
import AlgebraicFPP.PrincipalTypeNorm
import AlgebraicFPP.FundamentalBorel
import AlgebraicFPP.OrthogonalDescent

/-! Lowestness for the signature group without a prior choice of a Borel. -/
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

include K hP hc hN hpos in
theorem principal_lowest [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (R : SpinTorus D (E₀)) (ne : Nonempty (Fin a ⊕ Fin b))
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (hi : ∀ i, |((e₀).repr χ i).re| = 1/2)
    (ho : μ.Occurs (L).coaction)
    (H : 𝔤) [pc : (splitLevi P H).Presentation]
    (G₁ : PlaneFlags P (splitLevi P H) (Fin r → ℂ) r)
    (Z : Representations.{0} (splitLevi P H)) (q : Grade r) (x : Fin r → ℝ)
    (hF : IsFlag P (rationalStabilizerRestriction P.adjoint H) H (G₁.flag q))
    (hZ : finrank ℂ Z.V = 1)
    (hs : Representations.IsSubquotient (L) (G₁.series Z (parameter 1 x) q))
    (ξ : Dual ℂ (Fin r → ℂ)) :
    D.IsLowest (G₁.member Z (parameter 1 x) ξ origin q).coaction μ := by
  obtain ⟨_,Q',_,⟨C'⟩⟩ := D.fundamental_bottom hN hc hP
  let : Q'.ambientPair.Presentation := ABPTV.leviGroupPresentation Q' C'.levi_isLinearlyReductive
  have hz := signature_half_turn P hθ D Q' C' hD hε hδ R ne
  exact lowest_on_principal (P := P) (X := X) H K G₁ Z q x C' (E₀) R hF hZ hs ho hz hχ hi ne
    (fun hψ ↦ spin_cost_on_types P hθ D hD C' hε hδ hpos hN R hχ hψ hi) ξ

#print axioms principal_lowest
end ClassicalFPP.SectionSeven
