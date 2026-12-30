import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedInvariantFrames

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

variable (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H : h)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


private def extendColumns (i : I ↪ J) : (I → ℂ) →ₗ[ℂ] (J → ℂ) :=
  (Matrix.of fun a b ↦ if a = i b then (1 : ℂ) else 0).toLin'

private theorem extendColumns_at (i : I ↪ J) (v : I → ℂ) (a : I) :
    extendColumns i v (i a) = v a := by
  simp [extendColumns,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,i.injective.eq_iff]

private theorem extendColumns_outside (i : I ↪ J) (v : I → ℂ) (a : J) (ha : a ∉ Set.range i) :
    extendColumns i v a = 0 := by
  have h (b : I) : a ≠ i b := fun e ↦ ha ⟨b,e.symm⟩
  simp [extendColumns,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,h]

private theorem extendColumns_intertwines (i : I ↪ J) (M : Matrix J J ℂ)
    (hM : ∀ a ∉ Set.range i, ∀ b, M a (i b) = 0) (v : I → ℂ) :
    extendColumns i ((M.submatrix i i).toLin' v) = M.toLin' (extendColumns i v) := by
  have h : (extendColumns i).comp (M.submatrix i i).toLin' = M.toLin'.comp (extendColumns i) := by
    apply (Pi.basisFun ℂ I).ext
    intro b
    have he : extendColumns i (Pi.single b 1) = Pi.single (i b) 1 := by
      funext a
      rw [extendColumns,Matrix.toLin'_apply,Matrix.mulVec_single_one]
      simp [Matrix.col,Pi.single_apply]
    simp only [LinearMap.comp_apply,Pi.basisFun_apply,he,Matrix.toLin'_apply,
      Matrix.mulVec_single_one]
    funext a
    by_cases ha : a ∈ Set.range i
    · obtain ⟨a,rfl⟩ := ha
      rw [extendColumns_at]
      rfl
    · exact (extendColumns_outside i _ a ha).trans (hM a ha b).symm
  exact LinearMap.congr_fun h v

/-- A principal minor on a coordinate subspace preserved by the Borel
realizes the sum of its diagonal weights. -/
theorem occursOn_of_minor (i : I ↪ J)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ (J → ℂ)) (c : TauCeti.Comodule ℂ B (J → ℂ))
    (hd : letI := c
          ∀ D, d (j D) = lieAction (J → ℂ) D)
    (M : L → Matrix J J ℂ) (hM : ∀ X, d X = (M X).toLin')
    (μ : Module.Dual ℂ h)
    (ht : ∀ t : h, ∀ a ∉ Set.range i, ∀ b, M t.val a (i b) = 0)
    (hn : ∀ x : positiveRootSubalgebra h H, ∀ a ∉ Set.range i, ∀ b,
      M x.val a (i b) = 0)
    (hμ : ∀ t : h, ∑ b, M t.val (i b) (i b) = μ t)
    (hz : ∀ x : positiveRootSubalgebra h H, ∀ b, M x.val (i b) (i b) = 0) :
    OccursOn j h H μ := by
  have hi : Function.Injective (extendColumns i) := by
    intro v w e
    funext a
    exact (extendColumns_at i v a).symm.trans ((congrFun e _).trans (extendColumns_at i w a))
  apply occursOn_of_frame j h H d c hd μ (extendColumns i) hi
    (fun t ↦ ((M t.val).submatrix i i).toLin') (fun x ↦ ((M x.val).submatrix i i).toLin')
  · intro t v
    rw [hM]
    exact extendColumns_intertwines i _ (ht t) v
  · intro x v
    rw [hM]
    exact extendColumns_intertwines i _ (hn x) v
  · intro t
    rw [Matrix.trace_toLin'_eq]
    exact hμ t
  · intro x
    rw [Matrix.trace_toLin'_eq]
    exact Finset.sum_eq_zero fun b _ ↦ hz x b

end InvariantDifferentials
end ABPTV
end ClassicalFPP
