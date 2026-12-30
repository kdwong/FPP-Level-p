import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourOrdinarySmoothCharts
import ClassicalFPP.OrdinaryDiscreteTensorDerivative

/-! The inducing differential and the value of the action at the identity. -/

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
set_option maxHeartbeats 4600000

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
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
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

set_option maxRecDepth 6800 in
/-- The identification of the compact-finite coefficients intertwines
the normalized inducing differential on the actual real parabolic and
the ordinary inducing differential on all inducing vectors. -/
theorem centralOrdinary_projectiveInducingDifferential
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) (X : F.RealParabolicLie) (v : Z.V) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F X
    let P := J.data.outer.parabolicData
    let X₀ : P.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let c := J.data.outer.halfDensity.differential X₀ + (J.data.outerSplit.character ν).differential X₀
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    HasDerivAt (fun t : ℝ ↦ σ (F.parabolicRealExp (t • X)) (a v))
      (a (Z.action (P.projection X₀) v + c • v)) 0 := by
  intro Y P X₀ c a σ
  have he (u : PiTensorProduct ℂ (fun _ : Iplanes ↦ planeDiscreteCarrier)) :
      a (R.tensorEquiv u) = (planeProductStringEquiv u).val := by
    change (planeProductStringEquiv (R.tensorEquiv.symm (R.tensorEquiv u))).val = _
    rw [R.tensorEquiv.symm_apply_apply]
  exact R.normalized_tensor_derivative (P.projection X₀) c a.toLinearMap
    (fun t ↦ σ (F.parabolicRealExp (t • X)))
    (fun u ↦ (planeProductStringEquiv u).val) he
    (fun w ↦ centralOrdinarySchemeProjectiveAction_exp_hasDerivAt hs hpos mu hmu hlen hform
      J r hr F S ν X w) v

/-- Evaluation at the identity on an actual smooth section takes the
differentiated parabolic action to the prescribed ordinary inducing action. -/
theorem centralOrdinary_projectiveSection_parabolicEvaluation
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) (X : F.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F X
    let P := J.data.outer.parabolicData
    let X₀ : P.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let c := J.data.outer.halfDensity.differential X₀ + (J.data.outerSplit.character ν).differential X₀
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    let hσ := centralOrdinarySchemeProjectiveAction_continuous hs hpos mu hmu hlen hform J r hr F S ν
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    ∀ (f : W.toSubmodule) (v : Z.V), f.val.val 1 = a v →
      (smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p₀ X) f).val.val 1 =
        a (Z.action (P.projection X₀) v + c • v) := by
  intro Y P X₀ c a σ hσ W f v hv
  apply smoothCompactFiniteSectionsLieAction_parabolic_eval p₀ k₀ σ
    (F.originalRealParabolicInclusion_smooth hs) hσ f X
  rw [hv]
  exact centralOrdinary_projectiveInducingDifferential hs hpos mu hmu hlen hform F J hr Z S R ν X v

end Projective

end ClassicalFPP.SectionFour
