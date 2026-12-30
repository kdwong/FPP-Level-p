import SharedGK.Modules.Basic
import ClassicalFPP.SmoothSectionLinearAction
import ClassicalFPP.OrdinarySmoothParabolicAction
import ClassicalFPP.SectionFourOrdinarySmoothIntertwining
import ClassicalFPP.SectionFourOrdinarySmoothPlaneEvaluation
import ClassicalFPP.SectionFourOrdinaryParabolicDerivative

/-! The compact comparison intertwines the full differentiated actions. -/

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
set_option maxHeartbeats 3000000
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

/-- The ordinary induced module identifies with the actual smooth
compact-finite sections, preserving compact evaluation and the
differentiated right action. In this identification every prescribed
ordinary quotient retains its target and quotient map. -/
theorem centralOrdinary_exists_projectiveSmoothLieEquiv
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) :
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    let hσ := centralOrdinarySchemeProjectiveAction_continuous hs hpos mu hmu hlen hform J r hr F S ν
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    let E₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    let Γ := (smoothSectionLinearAction (I := Chart SpG) p₀ k₀ σ hσ).comp E₁.symm.toLinearEquiv.toLinearMap
    CartanPair.HasNormalizedLieEquivalence (IG := Chart SpG) (K := points ℝ XK ℝ)
      (P₀) J.leviPair J.data.outer (J.data.outerSplit.character ν) Z ε p₀ k₀ σ a.toLinearMap
      Γ := by
  intro σ hσ a E₁ Γ
  proof_checkpoint "projective sections: compact evaluation"
  have hc := centralOrdinary_exists_projectiveSmoothCompactEquiv hs hpos mu hmu hlen hform
    F J hJ hr Z (LinearLeviCoordinates.plane Fib _ (L)) S R ν
  let dp := LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p₀
  let iP := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F
  let D := smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ
  let i (Y : F.RealParabolicLie) : J.data.outer.parabolicData.parabolic :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] (iP Y).val, (iP Y).property⟩
  proof_checkpoint "projective sections: parabolic data"
  have hi (Y : F.RealParabolicLie) : E₁ ((1 : ℂ) ⊗ₜ[ℝ] dp Y) = (i Y).val := by
    rw [show E₁ = complexificationLieEquiv (realSymplecticDefiningLieEquiv n) from rfl,
      complexificationLieEquiv_tmul]
    exact congrArg (fun t : spR ↦ (1 : ℂ) ⊗ₜ[ℝ] t)
      (F.originalRealParabolicInclusion_differential hs hpos mu hmu hlen hform J hr Y)
  proof_checkpoint "projective sections: tangent identification"
  have hD := centralOrdinary_projectiveSection_parabolicEvaluation hs hpos mu hmu hlen hform
    F J hr Z S R ν
  proof_checkpoint "projective sections: applying the criterion"
  refine CartanPair.normalizedLieEquivalence_of_parabolic (IG := Chart SpG) (K := points ℝ XK ℝ)
    (P₀) J.leviPair J.data.outer (J.data.outerSplit.character ν) Z ε p₀ k₀ σ a.toLinearMap Γ hc
    (fun Y : F.RealParabolicLie ↦ E₁ (1 ⊗ₜ[ℝ] dp Y)) i hi
    (fun Y ↦ D (1 ⊗ₜ[ℝ] dp Y)) ?_ ?_
  · proof_checkpoint "projective sections: coefficient identity"
    exact fun Y f v hf ↦ hD Y f v hf
  · proof_checkpoint "projective sections: tangent criterion"
    intro X π W j hj
    proof_checkpoint "projective sections: compact intertwiner"
    have h := centralOrdinary_intertwines_of_parabolicEvaluation hs hpos mu hmu hlen hform
      F J hr X σ hσ j hj
    proof_checkpoint "projective sections: real Lie identity"
    checked_auxiliary => exact h

end Projective

end ClassicalFPP.SectionFour
