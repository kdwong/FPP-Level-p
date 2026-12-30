import SharedGK.Modules.Basic
import AlgebraicFPP.HCInflation
import AlgebraicFPP.CompactPointSurjection
import SharedGK.RationalRepresentations.Points

noncomputable section
open LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule ABPTV

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]

namespace ABPTV.Inflation

variable (p : Inflation A B)

theorem complex_point_pull (k : WithConv (B →ₐ[ℝ] ℝ)) :
    (complexPoint B k.ofConv).comp p.pullℂ.toAlgHom =
      complexPoint A ((pointPullback p.pull) k).ofConv := by
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro a
  rfl

/-- The downstairs compact group is realized on precisely the same
compact parameter space. Injectivity on coordinate rings gives
separation of regular functions. -/
def compact_image (K : CompactRealization B) : CompactRealization A where
  K := K.K
  point := (pointPullback p.pull).comp K.point
  separating := by
    intro a b h
    apply p.injectiveℂ
    apply K.separating
    intro k
    exact (congrArg (fun f ↦ (f : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) a)
      (p.complex_point_pull (K.point k))).trans ((h k).trans
        (congrArg (fun f ↦ (f : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) b)
          (p.complex_point_pull (K.point k))).symm)
  regular := by
    intro a
    refine (K.regular (p.pullℂ a)).congr ?_
    intro k
    exact DFunLike.congr_fun (p.complex_point_pull (K.point k)) a

/-- Every real compact point downstairs lifts to a real point upstairs. -/
theorem onto_real_points (K : CompactRealization B) :
    Function.Surjective (pointPullback (F := ℝ) p.pull) := by
  intro x
  obtain ⟨k,hk⟩ := (p.compact_image K).point_onto x
  exact ⟨K.point k,hk⟩

end ABPTV.Inflation
end ClassicalFPP
