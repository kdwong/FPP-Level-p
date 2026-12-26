import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearConnected
import ClassicalFPP.RetainedTypeAPositiveDeterminant
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! The positive determinant component in the general linear Levi. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

theorem connected_positive_linear (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J] :
    ConnectedSpace (GLPos J ℝ) := by
  let _ : ConnectedSpace (SpecialLinearGroup J ℝ) := connectedSpace_realSpecialLinearGroup
  let c (t : ℝ) : Units.posSubgroup ℝ := ⟨Units.mk0 (Real.exp t) (Real.exp_ne_zero t),
    Real.exp_pos t⟩
  let f : ℝ × SpecialLinearGroup J ℝ → GLPos J ℝ :=
    fun x ↦ positiveScalarSpecialLinearEquiv (c x.1, x.2)
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨⟨r,a⟩, rfl⟩ := positiveScalarSpecialLinearEquiv.surjective g
    have he : c (Real.log r.val.val) = r := Subtype.ext (Units.ext (Real.exp_log r.property))
    exact ⟨(Real.log r.val.val,a), congrArg
      (fun t ↦ positiveScalarSpecialLinearEquiv (t,a)) he⟩
  apply hs.connectedSpace
  apply continuous_induced_rng.mpr
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  change Continuous (fun x : ℝ × SpecialLinearGroup J ℝ ↦ (f x).val.val)
  simp only [f, positiveScalarSpecialLinearEquiv_matrix]
  exact (Real.continuous_exp.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)

theorem positive_maps_into_component {J G : Type*} [Fintype J] [DecidableEq J] [Nontrivial J]
    [TopologicalSpace G] [Group G] (f : GLPos J ℝ →* G) (hf : Continuous f)
    (A : GLPos J ℝ) : f A ∈ connectedComponent (1 : G) := by
  let _ := connected_positive_linear J
  have ha : A ∈ connectedComponent (1 : GLPos J ℝ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  simpa only [map_one] using hf.mapsTo_connectedComponent 1 ha

end ClassicalFPP.SectionSeven
