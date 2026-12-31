import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalMinimum
import AlgebraicFPP.PrincipalParity
import AlgebraicFPP.PrincipalInStages
import AlgebraicFPP.PrincipalLinePairing
import AlgebraicFPP.PrincipalMissingShort
import AlgebraicFPP.PrincipalBasedFlags
import AlgebraicFPP.SpinImageInStages
import AlgebraicFPP.CartanTwistedSimple

/-! Application of the principal induction comparisons in the prescribed compact frame. -/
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
theorem principal_at_frame
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hd : d ≤ 1)
    (R : SpinTorus D (E₀)) (ne : Nonempty (Fin a ⊕ Fin b))
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (hs : ∀ i, |((e₀).repr χ i).re| = 1/2)
    (hμ : μ.Occurs (L).coaction) (hframe : SpinLinePlanes P hθ f μ allowed)
    [pc : (N₀).Presentation]
    (G₁ : PlaneFlags P (N₀) (Fin c → ℂ) c)
    (hF : IsFlag P (u₀) (H₀) (G₁.flag (q₀)))
    (hpr : ∀ X, (G₁.split (q₀)).projection X = (E₁).coordinates X.val)
    (hb : G₁.flag (q₀) = splitInduction P (H₀) K hP (M.F.real _) (M.F.split _))
    (Z : Representations.{0} (N₀)) (hZ : finrank ℂ Z.V = 1)
    (hsub : Representations.IsSubquotient (L) (G₁.series Z (parameter 1 x) (q₀)))
    (C₀ : CartanEquivariant P)
    (hcomp : M.F.PrincipalFactors (q₀) K C₀ D M.n (U₀) G₁ Z)
    (T : PositiveCartan (𝔤)) (ht : T.positiveElement.val = H₀) :
    SpinPrincipalImages (I := I) (H₀) K hP (M.F.real _) (M.F.split _) (J₀) T ht
      (U₀) X μ ε δ x y allowed := by
  let j := Classical.choose hm.nonempty
  let : Nontrivial (𝔤) := ⟨⟨M.F.axis j,0,M.nz j⟩⟩
  have hl := principal_lowest P hθ D hD K hP hc hN hpos hε hδ R ne hχ hs hμ (H₀) G₁ Z
    (q₀) x hF hZ hsub (parameter 1 (slope I))
  exact M.F.initial_from_factors (X := X) (allowed := allowed) (U₀) K hP C₀ D hm hy hi ho
    M.nz M.perpendicular M.norm G₁ Z hF hpr hZ hsub hl hcomp
    (signature_line_decomposition P hθ f hframe) (signature_end_decomposition P hθ f hframe)
    (signature_angular_reverse P hθ f)
    (fun h _ _ hw i j hs hj ↦ M.missing_short h hw hs hj)
    (frame_odd f hd) (J₀) (M.direction (q₀) I) hb T ht

#print axioms principal_at_frame
end ClassicalFPP.SectionSeven
