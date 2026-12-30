import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourOrdinarySmoothPlaneQuotient

/-! The prescribed quotient of the smooth representation with the original quotient map. -/

noncomputable section
open Langlands.HarishChandra

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option maxRecDepth 6800
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000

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
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "ε" => CompactRealPoints.pointHom A
local notation "P₀" => originalSymplecticCartanPair n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G₀" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

open scoped SmoothSectionInstances


section Projective

open OrdinaryInduction RealPlane

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "L" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform

/-- The positive-plane inducing assertion of Lemma 4.4 realizes the
prescribed representation as a quotient of actual normalized smooth
induction at the initial parameter. The smooth quotient is the original
ordinary quotient composed with the inverse of the comparison. -/
theorem centralPlaneInducingDatum_actualSmoothQuotient

    (Y : HC.{0} (splitSymplecticPresentation n).pair) (hY : CentralPlaneInducingDatum hs hpos mu hmu hlen hform Y) :
    ∃ (J : SRV.InductionGeometry (G₀) (O) (T))
      (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := n) s))
      (ν : Module.Dual ℂ (G₀).splitSpace),
      S.card = j ∧ J.IsDominant ν ∧
      (∀ (H : (G₀).splitSpace) (H₀ : spR),
        H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) ∧
      ∃ (r' : centralSplitFunctions s hs)
        (hr' : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r')
        (F' : SplitFlagSmoothScheme r'.val)
        (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
          (LinearLeviCoordinates.plane Fib _ (L)) (L).compact (centralOrdinarySubsetSign s hs S)),
        PlaneSmoothQuotient hs hpos mu hmu hlen hform F' J hr' Z S R ν
          (ABPTV.inCoordinates (splitSymplecticPresentation n) Y) := by
  proof_checkpoint "smooth quotient: inducing data"
  refine Exists.elim hY fun J hJ ↦ ?_
  refine hJ.2.elim fun Z hZ ↦ ?_
  refine hZ.elim fun S hS ↦ ?_
  refine hS.elim fun ν hν ↦ ?_
  refine hν.2.2.2.1.elim fun R ↦ ?_
  refine (centralOrdinary_exists_flagSmoothScheme hs hpos mu hmu hlen hform J).elim
    fun r' hr ↦ ?_
  refine hr.elim fun hr' hF ↦ ?_
  refine hF.elim fun F' ↦ ?_
  refine ⟨J, Z, S, ν, hν.1, hν.2.1, hν.2.2.1, r', hr', F', R, ?_⟩
  proof_checkpoint "smooth quotient: applying comparison"
  exact planeSmoothQuotient_of_prescribed hs hpos mu hmu hlen hform F' J hJ.1 hr' Z S R ν
    (ABPTV.inCoordinates (splitSymplecticPresentation n) Y) hν.2.2.2.2

end Projective

end ClassicalFPP.SectionFour
