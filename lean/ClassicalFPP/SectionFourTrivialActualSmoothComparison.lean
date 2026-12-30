import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSplitSmoothEvaluation
import ClassicalFPP.SectionFourProposition45Auxiliary

/-! Compatibility of the smooth realization with normalized induction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n : ℕ} {c : Fin n → ℝ}

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of A)
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)
local notation "C" => lemma47SplitCompactCoordinate c
local notation "Cᵣ" => WithConv (C →ₐ[ℝ] ℝ)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => lemma47SplitCompactRealInclusion c
local notation "ε" => CompactRealPoints.pointHom A
local notation "ξ" => complexPointHom C
local notation "P₀" => originalSymplecticCartanPair n

open scoped SplitSmoothInstances

variable (F : SplitFlagSmoothScheme c)

local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "p₀" => realGroupHom F.parabolic.arrow
local notation "j₀" => F.compactParabolicInclusion

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left

/-- For normalized induction, an identification of the compact-finite
inducing vectors which intertwines their normalized parabolic differential
gives an equivalence with the genuinely differentiated smooth sections. -/
theorem SplitFlagSmoothScheme.exists_actualSmoothStandardEquiv
    {J : Type} [Fintype J] (d : J → ℝ) (t : J → ℂ)
    (Z : Representations (lemma47SplitLeviPair c))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] :
    let N := lemma47SplitNormalizedData c
    let χ := lemma47SplitDeterminantParameters c d t
    let X := (N.parameterFunctor χ (P₀).preservesBracket).obj Z
    let ev := N.parameterEvaluation (P₀).preservesBracket χ Z
    let π : Representation ℂ Kᵣ X.V := (pointRepresentation X.coaction).comp ε
    let ρ : Representation ℂ Cᵣ Z.V := (pointRepresentation Z.coaction).comp ξ
    let A₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    let p (Y : F.RealParabolicLie) := lemma47SplitRealParabolicTangent c (F.parabolicRealLieEquiv Y)
    ∀ (e₀ : Representation.Equiv π (smoothLocallyFinitePart chartK (coind i₀ ρ)).toRepresentation)
      (_he₀ : ∀ x u, (e₀ x).val.val u = ev (π u x))
      (σ : Representation ℂ (pt ⟶ (PG).X) V)
      (hσ : ∀ p, Continuous (σ p : V → V))
      (_hσsmooth : ∀ v ∈ kFiniteVectors (σ.comp (j₀)),
        ContMDiff (Chart PG) 𝓘(ℝ, V) ∞ (fun p ↦ σ p v))
      (a : ρ.IntertwiningMap (σ.comp (j₀)))
      (_ha : Function.Injective a) (_hfin : ∀ w ∈ kFiniteVectors (σ.comp (j₀)), ∃ z, a z = w)
      (_hact : ∀ (Y : F.RealParabolicLie) (z : Z.V),
        a (Z.action (N.parabolicData.projection (p Y)) z +
          deriv (fun r : ℝ ↦ (F.normalizationCharacter d t (F.parabolicRealExp (r • Y)) : ℂ)) 0 • z) =
          mvfderiv (Chart PG) (fun p ↦ σ p (a z)) 1 Y),
      let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
      ∃ E : Representation.Equiv π W.toRepresentation,
        (∀ x u, (E x).val.val (k₀ u) = a (ev (π u x))) ∧
        ∀ Y x, E (X.action (A₁ Y) x) =
          smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ Y (E x) := by
  intro N χ X ev π ρ A₁ p
  proof_checkpoint "split standard: statement checked"
  let B (Y : F.RealParabolicLie) (z : Z.V) :=
    Z.action (N.parabolicData.projection (p Y)) z +
      deriv (fun r : ℝ ↦ (F.normalizationCharacter d t (F.parabolicRealExp (r • Y)) : ℂ)) 0 • z
  have he : ∀ (Y : F.RealParabolicLie) (x : X.V),
      ev (X.action ((1 : ℂ) ⊗ₜ[ℝ] (F.parabolicRealLieEquiv Y).val) x) = B Y (ev x) := by
    intro Y x
    have hY : (1 : ℂ) ⊗ₜ[ℝ] (F.parabolicRealLieEquiv Y).val = (p Y).val := rfl
    proof_checkpoint "split standard: identified vector"
    have h₀ := N.parameterEvaluation_action (P₀).preservesBracket χ Z (p Y) x
    proof_checkpoint "split standard: normalized evaluation"
    have hd : deriv (fun r : ℝ ↦
          (F.normalizationCharacter d t (F.parabolicRealExp (r • Y)) : ℂ)) 0 =
        N.halfDensity.differential (p Y) + χ.differential (p Y) :=
      (F.normalization_hasDerivAt d t Y).deriv
    proof_checkpoint "split standard: normalized character"
    exact (congrArg (fun W ↦ ev (X.action W x)) hY).trans (h₀.trans
      (congrArg (fun q : ℂ ↦ Z.action (N.parabolicData.projection (p Y)) (ev x) + q • (ev x)) hd.symm))
  proof_checkpoint "split standard: tangent equality"
  have h := F.equiv_of_inducing_action (U := Z.V) (V := V) X ev ρ B he
  proof_checkpoint "split standard: identified compact vectors"
  checked_auxiliary => exact h

end ClassicalFPP.SectionFour
