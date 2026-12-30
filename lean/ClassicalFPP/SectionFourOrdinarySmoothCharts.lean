import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourOrdinaryActualParabolicTangent
import ClassicalFPP.SectionFourOrdinaryRealTangentSum
import ClassicalFPP.SectionFourOriginalCompactSchemeDifferential
import ClassicalFPP.OrdinarySmoothQuotientTransport
import ClassicalFPP.ParabolicCompactDerivatives
import ClassicalFPP.SectionFourOrdinaryProjectiveProductCompact
import ClassicalFPP.SectionFourOrdinarySchemeProjectiveAction
import ClassicalFPP.SectionFourOrdinaryActualCompactFactorization
import ClassicalFPP.ParabolicCompactSmoothness
import ClassicalFPP.SectionFourOrdinarySmoothCompactComparison
import ClassicalFPP.CompactCoinductionFiniteFibre
import ClassicalFPP.OrdinaryInductionSmoothSections
import ClassicalFPP.SectionFourProposition45Auxiliary

/-! Smooth structure on the real points of the symplectic group and its compact subgroup. -/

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
set_option maxHeartbeats 2700000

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

namespace SmoothSectionInstances

scoped instance : IsKilling ℝ spR := isKilling_sp
scoped instance : IsKilling ℂ g := isKilling_complexification

scoped instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
scoped instance : Smooth (KG).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A)))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
scoped instance compactSchemeSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
scoped instance : Smooth (XK ↘ Base) := compactSchemeSmooth
scoped instance : TopologicalSpace (points ℝ XK ℝ) := realPointsTopology XK
scoped instance : ChartedSpace (Fin (realPointsDimension XK) → ℝ) (points ℝ XK ℝ) :=
  realPointsChartedSpace XK

end SmoothSectionInstances

end ClassicalFPP.SectionFour
