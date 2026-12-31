import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalCorrespondence

/-! The inducing line at a dominant parameter. -/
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



include hc hN hpos hm ho in
theorem principal_initial_choice
    [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    (hp : HasSignatureAction P) (hd : d ≤ 1)
    (hs : Simple X) (hl : D.IsLowest (L).coaction μ)
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) (hz : AtZeroProjection P D χ)
    (he : OrientedSpectrum f X.obj.lieAction x) (hframe : SpinLinePlanes P hθ f μ allowed)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    PrincipalAtOrigin (X := X) P hθ D K hP M (x := x) hy hi := by
  have hC : 0 < c := Nat.zero_lt_of_lt hm.nonempty.choose.isLt
  letI := splitLeviPresentation P (H₀) K hP (M.F.real _)
  intro G₁ hF hpr hb
  let w := laws P hθ D hD hpos hN hp hc K hP hC hd f M X μ hs hl χ hχ hz x he
    hm.nonneg y hy hi ho G₁ hF hpr hb
  let Z := Classical.choose w
  have hZ : FineRestriction P (H₀) μ Z := (Classical.choose_spec w).1
  have hone := fine_character P hθ f M (q₀) hp hc hC hd hframe Z hZ
  exact ⟨Z,hone,(Classical.choose_spec w).2,
    ints P hθ D hD hpos hN hp hc K hP hC hd f M y hy hi G₁ hF hpr hb μ χ hχ hz Z hZ hone⟩

#print axioms principal_initial_choice
end ClassicalFPP.SectionSeven
