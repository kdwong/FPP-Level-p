import ClassicalFPP.SectionFourCoarseContentParabolic
import ClassicalFPP.SectionFourOriginalBottomInput

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "t" => originalNativeCompactCartan n

section Adapted
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (s : Fin n → ℝ) (hs : s ≠ 0)
  (ha : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n s)).re)
local notation "Q" => originalAdaptedGradingParabolic n μ hμ s hs ha
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s

private theorem exists_adaptedCartan_tangent (T : t) :
    ∃ Z : AlgebraicGroupLieAlgebra ℂ B,
      ((Q).leviPair.inclusion Z : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
        ((T.val : (P).k) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := by
  have hT : T.val ∈ ((Q).compactLeviTangent (compactCoordinateAlgebraicPointsSeparate n)).toSubmodule := by
    rw [(Q).compactLeviTangent_toSubmodule]
    exact originalFullCartan_le_gradedLevi n s (originalNativeCompactToFullCartan n T).property
  obtain ⟨Z, hZ⟩ := hT
  have hcompact := DFunLike.congr_fun
    ((Q).compactLieAtLeviGroup_inclusion (compactCoordinateAlgebraicPointsSeparate n)) Z
  exact ⟨Z, (DFunLike.congr_fun (Q).levi_inclusion Z).trans
    (hcompact.symm.trans (congrArg Subtype.val hZ))⟩

def originalAdaptedCartanTangent : t →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B :=
  (originalNativeCompactCartanBasis n).constr ℂ (fun i ↦ Classical.choose
    (exists_adaptedCartan_tangent n μ hμ s hs ha (originalNativeCompactCartanBasis n i)))

theorem originalAdaptedCartanTangent_eq (T : t) :
    ((Q).leviPair.inclusion (originalAdaptedCartanTangent n μ hμ s hs ha T) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
        ((T.val : (P).k) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := by
  let j := (Q).l.incl.toLinearMap.comp (Q).leviPair.inclusion.toLinearMap
  let i := (P).k.incl.toLinearMap.comp (t).incl.toLinearMap
  have he : j.comp (originalAdaptedCartanTangent n μ hμ s hs ha) = i := by
    apply (originalNativeCompactCartanBasis n).ext
    intro k
    change j (originalAdaptedCartanTangent n μ hμ s hs ha
      (originalNativeCompactCartanBasis n k)) = i (originalNativeCompactCartanBasis n k)
    rw [originalAdaptedCartanTangent, Module.Basis.constr_basis]
    exact Classical.choose_spec (exists_adaptedCartan_tangent n μ hμ s hs ha
      (originalNativeCompactCartanBasis n k))
  exact LinearMap.congr_fun he T

/-- Changing the adapted grading leaves the full Cartan, positive system
and invariant form unchanged. Only the compact Levi and its tangent change. -/
def originalAdaptedBottomLayerCartan : BottomLayerCartan (D) (Q) := by
  have hn : Nonempty (Fin n) := by
    by_contra hn
    exact hs (funext fun i ↦ (hn ⟨i⟩).elim)
  let i₀ := Classical.choice hn
  exact
    { ambientPoints := compactCoordinateAlgebraicPointsSeparate n
      leviPoints := compactLeviComplexAlgebraicPointsSeparate n s
      ambientConnected := compactOriginalCoordinate_connected n
      leviConnected := compactLeviComplexCoordinate_connected n s
      realAdjoint := originalSymplecticCartanPair_real n
      includeCompact := (originalNativeCartanEquiv n).toLinearMap
      include_eq := originalNativeCartanEquiv_include n
      projectCompact := (originalNativeCartanEquiv n).symm.toLinearMap
      project_eq := originalNativeCartanEquiv_project_eq n
      tangent := originalAdaptedCartanTangent n μ hμ s hs ha
      tangent_eq := originalAdaptedCartanTangent_eq n μ hμ s hs ha
      compactGrading := originalNativeCompactCartanParameter n s
      grading_eq := originalNativeCartanEquiv_parameter n s
      positiveElement := originalNativeCompactCartanParameter n (originalLowestPositiveVector μ)
      regular := fun α _ ↦ by
        change (α.1 ((originalNativeCartanEquiv n)
          (originalNativeCompactCartanParameter n (originalLowestPositiveVector μ)))).re ≠ 0
        rw [originalNativeCartanEquiv_parameter]
        exact (originalLowestPositiveCartan n μ hμ).regular α
      positive_full := fun α _ ↦ by
        change (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α ↔
          0 < (α.1 ((originalNativeCartanEquiv n)
            (originalNativeCompactCartanParameter n (originalLowestPositiveVector μ)))).re
        rw [originalNativeCartanEquiv_parameter]
        exact (originalLowestPositiveCartan n μ hμ).rootBase_isPos_iff α
      positive_compact := originalLowestPositiveCartan_compact_positivity n μ hμ
      form := originalNativeFullInvariantForm n i₀
      form_agrees := originalNativeFullInvariantForm_agrees n i₀ }

end Adapted

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => coarseContentParabolic n μ hμ hc

def coarseContentBottomLayerCartan : BottomLayerCartan (D) (Q) :=
  originalAdaptedBottomLayerCartan n μ hμ (signContentGrading (signedContent μ))
    (signContentGrading_ne_zero _ hc) (originalCoarseContentGrading_adapted n μ hμ)

local notation "C" => coarseContentBottomLayerCartan n μ hμ hc
local notation "ω" => originalNativeCompactWeight n

end ClassicalFPP.SectionFour
