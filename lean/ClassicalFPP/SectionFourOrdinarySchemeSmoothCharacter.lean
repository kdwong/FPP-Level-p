import ClassicalFPP.SectionFourOrdinarySchemeParameter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra

/-! Smoothness of the determinant parameter of the actual ordinary parabolic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix TauCeti LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted originalCompactComponentsLieGroup

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)
local notation "P" => (S.parabolic : Grp (Over Base))

private local instance schemeCharacterAffine : IsAffine (P).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

private local instance schemeCharacterSmooth : Smooth (P).X.hom := S.parabolic_smooth

/-- The defining matrix of a real point of the parabolic depends continuously on the point. -/
theorem continuous_parabolicMatrix :
    Continuous (fun p : pt ⟶ (P).X ↦ (S.parabolicRealEquiv p).val.val) := by
  let : TopologicalSpace (points ℝ (P).X.left ℝ) := realPointsTopology (P).X.left
  let f := S.parabolic.arrow ≫ bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
  have hf := Units.continuous_val.comp (continuous_generalLinearRealPointHom (P).X.left (n + n) f)
  apply continuous_matrix
  intro i j
  refine (hf.matrix_elem (finSumFinEquiv i) (finSumFinEquiv j)).congr fun p ↦ ?_
  change (generalLinearPointHom (P).X.left (n + n) ℝ f p : Matrix _ _ ℝ)
      (finSumFinEquiv i) (finSumFinEquiv j) = _
  exact symplecticDefiningPoint_entry (p ≫ S.parabolic.arrow.hom.hom) i j

variable {s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "C" => centralRealCartanChange s hs

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The determinant parameter on the actual real flag parabolic is
smooth for the real-points manifold of its smooth algebraic scheme. -/
theorem centralOrdinarySchemeParameterCharacter_smooth
    (x : centralSplitFunctions s hs) (F : SplitFlagSmoothScheme x.val)
    (ν : Module.Dual ℂ (G).splitSpace) :
    ContMDiff 𝓘(ℝ, Fin (realPointsDimension (F.parabolic : Grp (Over Base)).X.left) → ℝ)
      𝓘(ℝ, ℂ) ∞ (centralOrdinarySchemeParameterCharacter hs hpos mu hmu hlen hform x F ν) := by
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
  apply centralOrdinaryFlagParameterCharacter_continuous hs hpos mu hmu hlen hform x ν
    (F.originalParabolicRealEquiv hs)
  refine (continuous_parabolicMatrix F).congr fun p ↦ ?_
  let i := centralRealSplitFlagMixedEquiv hs x.val
  have hi := congrArg (fun q : symplecticSplitFlagParabolic x.val ↦ q.val.val)
    (i.apply_symm_apply (F.parabolicRealEquiv p))
  change ((C)⁻¹).val * (F.originalParabolicRealEquiv hs p).val.val * (((C)⁻¹)⁻¹).val =
    (F.parabolicRealEquiv p).val.val at hi
  simpa only [inv_inv] using hi.symm

end ClassicalFPP.SectionFour
