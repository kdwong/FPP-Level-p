import AlgebraicFPP.NestedNormalizedSubquotient
import AlgebraicFPP.OrthogonalPlaneSeries
import AlgebraicFPP.OrthogonalRelativeSeries
import AlgebraicFPP.OrthogonalRefinedParameter
import AlgebraicFPP.OrthogonalRefinedAngular

/-! Induction on an interval from a single finer parabolic, for either
lattice of the orthogonal groups. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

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

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "S₁" => intervalSupport (d₀)
local notation "L₁" => block (φ) (S₁) (X₀)
local notation "L₂" => block (φ) (S₁)ᶜ (X₀)
local notation "ho" => orthogonalCompactOpposite_involutive (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
local notation "F₁" => PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)


open SectionSeven SectionThree SectionFour
variable {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "Z₀" => ABPTV.BottomLayerInput.selectedLevi I h23
local notation "U₁" => CompactFactor.summandTangents Q (φ) (S₁)
local notation "U₂" => CompactFactor.summandTangents Q (φ) (S₁)ᶜ
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "A₂" => CompactFactor.coordinate (U₂)
local notation "f₁" e:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) e
local notation "𝓣" => OrthogonalSummand Q (φ) (S₁) C.realAdjoint (Z₀).inducing
local notation "𝓨" t:arg => ABPTV.inCoordinates (OrthogonalSummand.firstPresentation t)
  (OrthogonalSummand.Y t)

open CategoryTheory

variable {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β)
  (hg : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)


local notation "j₁" => intervalInclusion P hθ D Q C hD
local notation "ψ₁" => C.fineParameter I h23
local notation "c₀" => fullPlaneContent α β ε δ t

variable {F : UnitarySignatureContext P' p q} (N : UnitaryMatrixCoordinates F)


open LieModule
include hα hβ hg in
theorem plane_induction_of_finer [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hε : ε ≤ 1) (hδ : δ ≤ 1) (hz : 0 < z)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
    (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation]
    (C' : BottomLayerCartan D Q') (M : NestedNormalizedParabolicData Q' Q)
    (W : ABPTV.CorrespondingLeviDatum C' X I.weight I.lambdaA)
    (hv : ∀ i, ((e₀) i C'.compactGrading).re =
      intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))
    (hs : ∀ T, (W.parameter + Q'.rhoU) (C'.includeCompact T) = (ψ₁) (C.includeCompact T))
    (hr : W.parameter ∈ Q'.C.rootSystem.rootSpan ℝ)
    (hZ : Representations.IsSubquotient (Z₀).inducing
      ((M.relative.rightInductionFunctor Q.levi_preservesBracket M.relative.degree).obj W.inducing))
    (std : N.IsStandard) :
    PlaneInduction P hθ D Q C hD s I h23 N R := by
  intro T hT E d hd u hw hν π Y hπ hY _ _ χ hd' _ f
  have hm := selected_interval_sites P hθ D Q C hD s I h23 (R := R)
    U hα hβ hg h₁ h₂ u hw
  have hω := refined_angular_weight P hθ D Q C hD s (R := R)
    U hα hβ hz hd hm Q' C' hg hv I.weight (Z₀).lowestWeight W.lowestWeight
    (Z₀).weight_shift W.weight_shift h₁ h₂ u hw
  have hθ' := signature_refined_parameter P hθ D Q C hD s (R := R)
    U hα hβ hz hd hm Q' C' hg hv hε hδ (ψ₁) W.parameter hs hr u hν
  have hlift := M.lift_normalized_subquotient C' C
    (Q'.compactLevi_connected C.ambientConnected) (Z₀).irreducible hZ W.lowest (Z₀).lowest
    (W.weight_shift.symm.trans (Z₀).weight_shift) W.character
  exact signature_induced_plane P hθ D Q C hD s (R := R) Q' C' U K
    hg hv hα hβ hz hd hm std u M (Z₀).inducing
    W.inducing W.irreducible W.harishChandra hlift W.lowestType W.lowestWeight W.lowest hω
    W.parameter W.character hθ' T hT E π Y hπ hY χ hd' f

end ClassicalFPP.SectionSix
