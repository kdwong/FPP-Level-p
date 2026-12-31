import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalInitialChoice
import AlgebraicFPP.PrincipalSpinWeight
import AlgebraicFPP.PrincipalZeroProjection

/-! The spin principal series along a prescribed moving face. -/
noncomputable section
set_option Elab.async false
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4100
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open Axes CategoryTheory OrdinaryGrading.OrthogonalAxes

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


variable {c d : ℕ}
    {f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c}
    (M : LineAxes P hθ f)
    {x y : Fin c → ℝ} {I : Finset (Fin c)} {allowed : CompactType A₀ → Prop}
    (hm : LineMotion d x I) (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
    (ho : ∀ i j, x i < x j → y i < y j)
local notation "q₀" => initial hy hi
local notation "H₀" => M.F.H (initial hy hi).val
local notation "u₀" => rationalStabilizerRestriction P.adjoint (H₀)
local notation "N₀" => splitLevi P (H₀)
local notation "U₀" => signaturePlane P hθ f
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "E₁" => M.F.dualAxes (q₀) M.nz M.perpendicular




include hc hN hpos hm hy hi ho in
theorem principal_at_oriented_axes
    (hp : HasSignatureAction P) (hε : ε ≤ 1) (hδ : δ ≤ 1) (hd : d ≤ 1)
    (R : SpinTorus D (E₀)) (ne : Nonempty (Fin a ⊕ Fin b))
    (s : PlaneSigns a b ε δ) (hz : ∀ i, contents (0 : Weight a) (0 : Weight b) ε δ i = 0)
    (hs : Simple X) (hl : μ.Occurs (L).coaction)
    (hχ : D.IsHighestWeight μ (spinRows (s.basis (e₀)) 0 0))
    (he : OrientedSpectrum f X.obj.lieAction x) (hframe : SpinLinePlanes P hθ f μ allowed)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    ProjectedSpinImages P hθ K hP f y X μ x I allowed := by
  let M := Classical.choice (line_axes P hθ f hp hc)
  let : Nontrivial (𝔤) := ⟨_,_,M.nz hm.nonempty.choose⟩
  have wh := spin_entries_half P hθ D hD s
  have low := (lowest_half_type P hθ D hD hP hc hN hpos hε hδ R ne hχ wh hs hl).2
  have hw := spin_at_zero P hθ D hD hP hc hN hpos hε hδ s hz hχ
  have origin := principal_initial_choice P hθ D hD K hP hc hN hpos M hm hy hi ho
    hp hd hs low hχ hw he hframe laws ints
  exact principal_projection P hθ D hD K hP hc hN hpos M hm hy hi ho hε hδ hd R ne
    hχ wh hl hframe origin

#print axioms principal_at_oriented_axes
end ClassicalFPP.SectionSeven
