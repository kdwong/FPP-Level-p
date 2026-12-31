import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalCompactMetric
import AlgebraicFPP.PrincipalCentralSpin

/-! The spin norm bound on any compact type of the same central sign. -/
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
set_option maxHeartbeats 1000000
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

include C in
theorem signed_rows_on_type (hε : ε ≤ 1) (hδ : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (R : SpinTorus D (E₀)) (hg : ∀ w, RationalComodule.atPoint R.z μ.action w = -w)
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) :
    GenuineRows (e₀) ε δ χ := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := signature_row_bounds P hθ D hD C hpos hχ
  have h := odd_on_spin_type (E₀) R hg hχ
  exact ⟨signed_spin_row hε (fun i ↦ h (.inl i)) ha ha',
    signed_spin_row hδ (fun i ↦ h (.inr i)) hb hb'⟩

include C in
theorem spin_cost_on_types (hε : ε ≤ 1) (hδ : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (hN : D.HasKillingNorm) (R : SpinTorus D (E₀))
    {τ : CompactType A₀} {χ ψ : Dual ℂ D.h}
    (hχ : D.IsHighestWeight μ χ) (hψ : D.IsHighestWeight τ ψ)
    (hs : ∀ i, |((e₀).repr χ i).re| = 1/2)
    (hg : ∀ w, RationalComodule.atPoint R.z μ.action w = -w)
    (ht : ∀ w, RationalComodule.atPoint R.z τ.action w = -w) :
    D.cost χ ≤ D.cost ψ := by
  obtain ⟨_,hc,hf⟩ := compact_gram_of_killing P hθ D hD C hε hδ hN
  exact GenuineRows.cost_le (e₀)
    (signed_rows_on_type P hθ D hD C hε hδ hpos R hg hχ)
    (signed_rows_on_type P hθ D hD C hε hδ hpos R ht hψ) hs
    (signature_original_shifted_weight_coordinates P D hθ hD hpos hε hδ) hc hf

#print axioms spin_cost_on_types
end ClassicalFPP.SectionSeven
