import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalRefinedCharacter
import AlgebraicFPP.OrthogonalRefinedLine
import AlgebraicFPP.OrthogonalRefinedCut
import AlgebraicFPP.OrthogonalRefinedBlock
import AlgebraicFPP.OrthogonalRefinedSeries
import AlgebraicFPP.UnitaryRealBlock
/-! From the lowest vector and the labelled character of the refined
Levi to the unitary principal and cohomologically induced series. -/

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

open IsotropicRescaling
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "w₀" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "σ" => complexificationConjugation
  (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))
local notation "θ" => complexificationLieEquiv P.theta

variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation] (C' : BottomLayerCartan D Q')
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  {F : UnitarySignatureContext P' p q} {N : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {r : ℝ}
  (U : PositiveInterval α β ε δ t R.top R.bottom)
local notation "e₂" => s.fullBasis (signatureOriginalFullCartanDualBasis
  (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q' C' hD)
local notation "L₃" => block (φ) (S₁) Q'.grading.val
local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E
open SectionFour SectionSeven CategoryTheory ABPTV

theorem signature_induced_plane [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀)
    (ht : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i)
    (hv : ∀ i, ((e₀) i C'.compactGrading).re =
      intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))
    (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
    (hd : d.IsValid) (hm : R.Matches d r)
    (std : N.IsStandard) (u : ℝ)
    (M : NestedNormalizedParabolicData Q' Q)
    (Z : Representations.{0} Q.leviPair)
    (W : Representations.{0} Q'.leviPair) (hi : W.IsIrreducible) (hc : W.IsHarishChandra)
    (hs : M.relative.LiftsFromSubquotients Z W)
    (τ : LeviCompactType B') (ζ : Dual ℂ D.h) (hτ : C'.IsLeviLowest W τ ζ)
    (hw : ∀ i, (e₀).repr ζ (R.inclusion i) = (d.angularWeight i : ℂ) - (u : ℂ))
    (ν : Dual ℂ Q'.C.h) (hχ : Q'.HasLeviInfinitesimalCharacter W ν)
    (hν : d.InducingCharacter u (fun j ↦ (e₂).repr ν (R.fullIndex j)))
    (T : OrthogonalSummand Q (φ) (S₁) C.realAdjoint Z) (hT : T.CompatibleComplement)
    (E : F₁) (π : PairCover F.conjugation T.firstReal) (Y : Representations.{0} P')
    (hπ : ∀ x, N.lie (π.lie x) = (f₁ E) x)
    (hY : Y.IsIrreducible)
    (χ : PairCharacter T.first) (hχ' : χ.differential = N.shiftTrace π u)
    (f : π.shifted χ Y ≅ inCoordinates T.firstPresentation T.Y) :
    N.InInducedSeries d Y := by
  obtain ⟨B₁,D₁,_,_,_,_,L,hB⟩ := std.real_coordinates hd
  let O := signatureRefinedCut P hθ D Q C hD s (R := R) Q' C' U ht hv
  let g := (f₁ E).trans N.lie.symm
  have hπ' (x : L₁) : g x = π.lie x := by
    exact (congrArg (fun y ↦ N.lie.symm y) (hπ x).symm).trans (N.lie.symm_apply_apply _)
  have hg (x : L₁) : N.lie (g x) = (f₁ E) x := N.lie.apply_symm_apply _
  have hh (x : L₁) (y : L₂) :=
    normalizedPlaneFactor_refinement P hθ D Q C hD s (R := R) Q' C' U
      ht hv hα hβ hz hd hm L E x y (g x) (hg x)
  have hm' (x : L₁) (y : L₂) : x.val + y.val ∈ Q'.l ↔ g x ∈ L.levi :=
    (hh x y).2.1
  let e := O.firstLevi g L.levi hm'
  have he (x : L₃) : N.lie (e x).val = (f₁ E) (LieSubalgebra.inclusion O.left x) := by
    exact (congrArg (fun y ↦ N.lie y) (O.firstLevi_apply g L.levi hm' x)).trans (hg _)
  exact OrthogonalRefinement.in_series L O g hm' K C C.realAdjoint T hT
    hd u W hi hc
    (signature_refined_line P hθ D Q C hD s (R := R) Q' C' L E O e he W τ ζ hτ u hw)
    (signature_refined_character P hθ D Q C hD s (R := R) Q' C' L E O e he W ν hχ u hν)
    (fun x y ↦ (hh x y).1) (fun x y ↦ (hh x y).2.2) hB M hs π hπ' Y hY χ hχ' f

end ClassicalFPP.SectionSix
