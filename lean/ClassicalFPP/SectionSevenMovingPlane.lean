import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSevenAmbient
import ClassicalFPP.SectionSevenExceptionalWeights
import ClassicalFPP.SectionSevenVectorRule
import ClassicalFPP.SectionSevenBottom

/-! The moving plane of Lemma 7.3 in the original compact Cartan.
The first noncompact level is that of the given Harish--Chandra
module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin a) (Fin 1) (Fin b)
local notation "color" => orthogonalRowColor (Fin 0) (Fin a) (Fin 1) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {α : Weight a} {β : Weight b} {lam : Dual ℂ D.h}

variable {h23 : ABPTV.Theorem23Statement P} {μ : CompactType A₀}

/-- The first plane of least moving degree, after reordering
equal degrees. The resulting highest weight is compact
dominant and belongs to the tensor of the lowest type with the
noncompact tangent representation. -/
theorem lemma73_ambient (hpos : D.positiveElement = T₀)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β)) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    {w : FullIndex a b 0 1 → ℝ} {h : ℝ} {U : Cut α β} {x : Fin (rank α β) → ℝ}
    (E : Exceptional (contents α β 0 1) w h) (R : Parameters U w x)
    (good : ¬ IntegralDatum.Separated (contents α β 0 1) w)
    (chains : PositiveFactors (e₀) X μ h23 α β 0 1 w)
    (hp : H.PositiveOnFirstNoncompactLevel D) :
    ∃ (π : Equiv.Perm (Fin (rank α β))) (j : Fin (rank α β)),
      (∀ i, U.degree (π i) = U.degree i) ∧ Parameters U w (x ∘ π) ∧
      Planes (multiplicity α β) U.degree (x ∘ π) h ∧ Selected U (x ∘ π) h j ∧
      let ψ := spinRows (e₀) α β + e₀ (.inl (tailIndex U.size j))
      C.compactDominant ψ ∧
        ∃ τ, D.IsHighestWeight τ ψ ∧ D.IsNeighbor μ τ ∧
          τ.isotypic (ABPTV.inCoordinates ρP X).coaction ≤ ABPTV.firstLevel ρP D X := by
  have hr : RealRows (e₀) := signature_real_rows P hθ D hD
  have rule := standardSpinVectorRule P hθ D hD (by decide) (by decide) hpos
    C.ambientPoints C.ambientConnected
  obtain ⟨π,j,he,hR,hB,S⟩ :=
    lemma73 hr hμ hlow H hH rule E R good chains (positive_excludes_indefinite H hp)
  exact ⟨π,j,he,hR,hB,S,S.ambient (e₀) hr rule hμ hlow C⟩

end ClassicalFPP.SectionSeven
