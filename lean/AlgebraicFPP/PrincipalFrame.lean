import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalAtOrientedAxes

/-! Choice of the orientation without changing the face. -/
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




include hc hN hpos hm hy hi ho f in
theorem principal_on_frame
    (hp : HasSignatureAction P) (hε : ε ≤ 1) (hδ : δ ≤ 1) (hd : d ≤ 1)
    (R : SpinTorus D (E₀)) (hcard : 2 < Fintype.card (J))
    (s : PlaneSigns a b ε δ) (hz : ∀ i, contents (0 : Weight a) (0 : Weight b) ε δ i = 0)
    (hs : Simple X) (hl : μ.Occurs (L).coaction)
    (hχ : D.IsHighestWeight μ (spinRows (s.basis (e₀)) 0 0))
    (he : PrincipalSpectrum P hθ D hD X.obj.lieAction x)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    ∃ u : Equiv.Perm (Fin (c+d)), ∀ allowed, SpinLinePlanes P hθ (f.reorder u) μ allowed →
      ProjectedSpinImages P hθ K hP (f.reorder u) y X μ x I allowed := by
  have hn := f.frame_size hcard
  obtain ⟨u, hu⟩ := oriented_spectrum P hθ D hD f (by omega) he
  exact ⟨u, fun _ h ↦ principal_at_oriented_axes P hθ D hD K hP hc hN hpos
    hm hy hi ho hp hε hδ hd R (frame_nonempty hε hδ hcard) s hz hs hl hχ hu h laws ints⟩

#print axioms principal_on_frame
end ClassicalFPP.SectionSeven
