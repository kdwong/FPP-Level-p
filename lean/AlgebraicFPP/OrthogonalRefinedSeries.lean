import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryShiftTrace
import AlgebraicFPP.CoveredTensorIso
import AlgebraicFPP.OrthogonalRefinedQuotient
import AlgebraicFPP.UnitaryLeviSubquotient

/-! Relative induction on the selected unitary summand of a paired Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g


variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'}
local notation "L₁" => block φ s Q.grading.val
local notation "L₂" => block φ sᶜ Q.grading.val
local notation "L₃" => block φ s Q'.grading.val
local notation "L₄" => block φ sᶜ Q'.grading.val

open ABPTV SectionFour SectionSeven Langlands.HarishChandra CategoryTheory
namespace OrthogonalRefinement
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] [Q'.ambientPair.Presentation]
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  {p q : ℕ} {Γ : UnitarySignatureContext P' p q} {C : UnitaryMatrixCoordinates Γ}
  {B' D' : Type} [CommRing B'] [HopfAlgebra ℝ B'] [CommRing D'] [HopfAlgebra ℂ D']
  {d : UnitaryBlockDatum p q} (R : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B') D')
  (D : OrthogonalRefinement Q Q' φ s)
  (e : block φ s Q.grading.val ≃ₗ⁅ℂ⁆ g')
  (h : ∀ (x : block φ s Q.grading.val) (y : block φ sᶜ Q.grading.val),
    x.val + y.val ∈ Q'.l ↔ e x ∈ R.levi)
local notation "e₃" => OrthogonalRefinement.firstLevi D e R.levi h
local notation "J₀" => OrthogonalRefinement.product D R.levi (e₃)
local notation "j₀" => (J₀).toLieHom.comp (LieHom.inl ℂ R.levi (L₄))
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "U₃" => summandTangents Q' φ s
local notation "A₃" => coordinate (U₃)

theorem in_series [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (K : CompactRealization A) {D₀ : CompactWeightData P}
    (V : BottomLayerCartan D₀ Q)
    (hP : P.AdjointDefinedOverReal) {Z : Representations.{0} Q.leviPair}
    (T : OrthogonalSummand Q φ s hP Z) (hT : T.CompatibleComplement)
    (hd : d.IsValid) (u : ℝ)
    (U : Representations.{0} Q'.leviPair) (hi : U.IsIrreducible) (hc : U.IsHarishChandra)
    (ha : R.HasAngularLine u (U.action.comp (j₀)))
    (hχ : R.HasBlockCharacter u (U.action.comp (j₀)))
    (hp : ∀ (x : L₁) (y : L₂), x.val + y.val ∈ Q'.q ↔ e x ∈ R.parabolic)
    (hr : ∀ (x : L₁) (y : L₂), x.val + y.val ∈ Q'.u ↔ e x ∈ R.radical ∧ y = 0)
    (hB : ∀ z : ℂ ⊗[ℝ] B', z*z = z → z = 0 ∨ z = 1)
    (N : NestedNormalizedParabolicData Q' Q)
    (hs : N.relative.LiftsFromSubquotients Z U)
    (π : PairCover Γ.conjugation T.firstReal) (hπ : ∀ x, e x = π.lie x)
    (X : Representations.{0} P') (hX : X.IsIrreducible)
    (χ : PairCharacter T.first) (hdiff : χ.differential = C.shiftTrace π u)
    (f : π.shifted χ X ≅ inCoordinates T.firstPresentation T.Y) :
    C.InInducedSeries d X := by
  letI := CompactFactor.finite_type (U₁)
  letI := CompactFactor.finite_type (U₂)
  have hk := V.ambientConnected
  refine R.first_of_levi_subquotient T.second N π (compact K (U₁)) (compact K (U₂))
    (Q'.compactLevi_connected hk) hB (generated_connected (U₂)) (generated_connected (U₁))
    T.coordinate_real χ (T.cover.replaceFirst f) ?_ ?_ ?_ hd hX T.irreducible.1 ?_ hs
  · intro x y
    rw [T.cover.replaceFirst_lie f,T.sum,← hπ]
    exact hp x y
  · intro x y
    rw [T.cover.replaceFirst_lie f,T.sum,← hπ]
    exact h x y
  · intro x y
    rw [T.cover.replaceFirst_lie f,T.sum,← hπ]
    exact hr x y
  have h₁ : (fun x ↦ e x) = π.lie := funext hπ
  have h₂ : (fun x ↦ -(u : ℂ) * (C.lie (e x)).trace) = χ.differential := by
    funext x
    rw [hdiff,C.shiftTrace_apply,← hπ]
  have hq := subquotient R D e h K hk hP T hT hd u U hi hc ha hχ
  rw [T.cover.replaceFirst_lie f,← h₁,← h₂]
  simpa only [T.sum] using hq

end OrthogonalRefinement
end ClassicalFPP.CompactFactor
