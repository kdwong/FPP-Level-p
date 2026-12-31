import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalAtFrame

/-! Use the distinguished ordinary flag, with the actual Levi and its compact group. -/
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


/-- The inducing module belongs to the compact centralizer of a regular grading.
The assertion is at the initial parameter alone. -/
def PrincipalAtOrigin : Prop :=
  letI := splitLeviPresentation P (H₀) K hP (M.F.real _)
  ∀ G₁ : PlaneFlags P (N₀) (Fin c → ℂ) c,
    (∀ b, IsFlag P (u₀) (M.F.H b.val) (G₁.flag b)) →
    (∀ b X, (G₁.split b).projection X = (E₁).coordinates X.val) →
    G₁.flag (q₀) = splitInduction P (H₀) K hP (M.F.real _) (M.F.split _) →
    ∃ Z : Representations.{0} (N₀), finrank ℂ Z.V = 1 ∧
      Representations.IsSubquotient (L) (G₁.series Z (parameter 1 x) (q₀)) ∧
      ∃ C₀ : CartanEquivariant P, M.F.PrincipalFactors (q₀) K C₀ D M.n (U₀) G₁ Z

include hc hN hpos hm ho in
theorem principal_projection
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hd : d ≤ 1)
    (R : SpinTorus D (E₀)) (ne : Nonempty (Fin a ⊕ Fin b))
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (hs : ∀ i, |((e₀).repr χ i).re| = 1/2)
    (hμ : μ.Occurs (L).coaction) (hframe : SpinLinePlanes P hθ f μ allowed)
    (hz : PrincipalAtOrigin (X := X) P hθ D K hP M (x := x) hy hi) :
    ProjectedSpinImages P hθ K hP f y X μ x I allowed := by
  unfold ProjectedSpinImages
  rw [← M.grading y]
  intro hr hp T ht
  letI := splitLeviPresentation P (H₀) K hP (M.F.real _)
  obtain ⟨G₁,hF,hpr,hb⟩ := M.F.based_chambers (q₀) M.nz M.perpendicular K hP
  obtain ⟨Z,hZ,hsub,C₀,hcomp⟩ := hz G₁ hF hpr hb
  exact principal_at_frame P hθ D hD K hP hc hN hpos M hm hy hi ho hε hδ hd R ne hχ hs
    hμ hframe G₁ (hF _) (hpr _) hb Z hZ hsub C₀ hcomp T ht

#print axioms principal_projection
end ClassicalFPP.SectionSeven
