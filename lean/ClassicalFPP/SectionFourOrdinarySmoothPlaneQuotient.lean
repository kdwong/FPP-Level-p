import SharedGK.Modules.Basic
import ClassicalFPP.OrdinarySmoothPrescribedQuotient
import ClassicalFPP.SectionFourOrdinaryActualSmoothEquivalence

/-! The prescribed quotient of a normalized plane series. -/

noncomputable section
open Langlands.HarishChandra

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s) (mu : Fin n → ℤ)
  (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of A)
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Cᵣ" => WithConv (O₀ →ₐ[ℝ] ℝ)
local notation "ε" => CompactRealPoints.pointHom A
local notation "ξ" => complexPointHom O₀
local notation "P₀" => originalSymplecticCartanPair n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G₀" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

open scoped SmoothSectionInstances


variable {r : centralSplitFunctions s hs} (F : SplitFlagSmoothScheme r.val)
local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "p₀" => F.originalRealParabolicInclusion hs

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left


section Projective

open OrdinaryInduction RealPlane

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "Iplanes" => LinearLeviPlaneIndices Fib
local notation "L" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n

/-- The ordinary quotient and the smooth quotient with the comparison
map preserving evaluation on every compact translate. -/
abbrev PlaneSmoothQuotient
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace)
    (Y : Representations.{0} (P₀).pairCoordinates) : Prop :=
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    let hσ := centralOrdinarySchemeProjectiveAction_continuous hs hpos mu hmu hlen hform J r hr F S ν
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    let E₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    let Γ := (smoothSectionLinearAction (I := Chart SpG) p₀ k₀ σ hσ).comp E₁.symm.toLinearEquiv.toLinearMap
    CartanPair.HasNormalizedSmoothQuotient (IG := Chart SpG) (K := points ℝ XK ℝ)
      (P₀) J.leviPair J.data.outer (J.data.outerSplit.character ν) Z ε p₀ k₀ σ a.toLinearMap
      Γ Y

/-- The comparison of ordinary induction with smooth sections carries
a prescribed quotient to the same target. -/
theorem planeSmoothQuotient_of_prescribed
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace)
    (Y : Representations.{0} (P₀).pairCoordinates)
    (hq : ComparisonData.IsPrescribedQuotient (P := (P₀)) Y (J.data.ordinaryFrom Z ν)) :
    PlaneSmoothQuotient hs hpos mu hmu hlen hform F J hr Z S R ν Y := by
  delta PlaneSmoothQuotient
  intro σ hσ a E₁ Γ
  proof_checkpoint "plane quotient: actions"
  have t := CartanPair.normalizedSmoothQuotient_of_prescribed
    (IG := Chart SpG) (K := points ℝ XK ℝ) (V := planeProductFunctions Iplanes)
    (P₀) J.leviPair J.data.outer (J.data.outerSplit.character ν) Z ε p₀ k₀ σ a.toLinearMap Γ
  proof_checkpoint "plane quotient: transfer"
  have act := t Y
  proof_checkpoint "plane quotient: target"
  unfold ComparisonData.ordinaryFrom at hq
  proof_checkpoint "plane quotient: expanded source"
  have he := centralOrdinary_exists_projectiveSmoothLieEquiv hs hpos mu hmu hlen hform
    F J hJ hr Z S R ν
  dsimp only at he
  proof_checkpoint "plane quotient: imposing equivariance"
  -- Apply the two hypotheses together, keeping the prescribed map fixed.
  checked_auxiliary =>
    run_tac Lean.Elab.Tactic.withMainContext do
      let transfer := (← Lean.Meta.getLocalDeclFromUserName `act).toExpr
      let args ← #[`hq, `he].mapM fun x ↦
        return (← Lean.Meta.getLocalDeclFromUserName x).toExpr
      Lean.Elab.Tactic.closeMainGoal `exact (Lean.mkAppN transfer args)

end Projective

end ClassicalFPP.SectionFour
