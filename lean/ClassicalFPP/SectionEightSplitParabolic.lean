import ClassicalFPP.SectionEightPlaneCayley
import ClassicalFPP.SectionEightSplitPlane
import ClassicalFPP.ConjugateCartanGrading

/-! The minimal parabolic grading and its intersection with the
complexified maximal compact algebra. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix InnerConjugacy

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {x : Fin n → ℝ}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

namespace StarCoordinates
variable (C : StarCoordinates D n) (hd : n = 2*r + δ)

/-- The ordinary parabolic graded by the split element. -/
def splitParabolic : LieSubalgebra ℂ (𝔤) := nonnegativeAdjointSubalgebra (C.splitElement hd)

/-- The positive-root vector in the rank-one subalgebra on one plane. -/
def raisingPlane (i : Fin r) : 𝔤 :=
  ((C.splitCoroot hd i : P.k) : 𝔤) - (C.splitPositive hd i - C.splitNegative hd i)

theorem splitAxis_theta (i : Fin r) : θ (C.splitAxis hd i) = -C.splitAxis hd i := by
  exact (cartan_noncompact_iff_complexTheta_neg (P := P) _).mp
    (P.p.add_mem (C.positivePlane_mem (planeFirst hd i) (planeSecond hd i))
      (C.negativePlane_mem (planeFirst hd i) (planeSecond hd i)))

theorem splitElement_theta : θ (C.splitElement hd) = -C.splitElement hd := by
  simp only [splitElement,map_sum,map_smul,C.splitAxis_theta,smul_neg,Finset.sum_neg_distrib]

theorem splitAxis_abelian (i j : Fin r) : ⁅C.splitAxis hd i,C.splitAxis hd j⁆ = 0 := by
  by_cases h : i = j
  · rw [h,lie_self]
  have he := C.splitAxis_commute hd i j h
  rw [splitAxis,add_lie,he.1,he.2,add_zero]

private theorem scaled_bracket (a : ℂ) (X Y : 𝔤) : ⁅a • X,Y⁆ = a • ⁅X,Y⁆ :=
  smul_lie a X Y

private theorem bracket_diff (X Y Z : 𝔤) : ⁅X,Y-Z⁆ = ⁅X,Y⁆ - ⁅X,Z⁆ :=
  lie_sub X Y Z

theorem splitAxis_mem (i : Fin r) : C.splitAxis hd i ∈ C.splitParabolic hd := by
  apply Submodule.mem_iSup_of_mem ⟨0,le_refl 0⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅C.splitElement hd,C.splitAxis hd i⁆ = (0:ℂ) • C.splitAxis hd i
  simp only [splitElement,sum_lie,scaled_bracket,C.splitAxis_abelian,smul_zero,
    Finset.sum_const_zero,zero_smul]

theorem raisingPlane_eigen (i : Fin r) :
    ⁅C.splitElement hd,C.raisingPlane hd i⁆ =
      (2 * ((r:ℂ) - i.val)) • C.raisingPlane hd i := by
  rw [splitElement,sum_lie,Finset.sum_eq_single i]
  · have h : ⁅C.splitAxis hd i,C.raisingPlane hd i⁆ = (2:ℂ) • C.raisingPlane hd i :=
      plane_positive_root (C.split_triple hd i)
    rw [scaled_bracket,h,smul_smul,mul_comm]
  · intro j _ hj
    have ht : ⁅C.splitAxis hd j,((C.splitCoroot hd i : P.k) : 𝔤)⁆ = 0 := by
      obtain ⟨he,hf⟩ := C.splitCoroot_commute hd j i hj
      rw [splitAxis,add_lie,he,hf,add_zero]
    obtain ⟨he,hf⟩ := C.splitAxis_commute hd i j hj.symm
    rw [scaled_bracket,raisingPlane,bracket_diff,ht,← lie_skew (C.splitAxis hd j),sub_lie,he,hf]
    simp
  simp

theorem raisingPlane_mem (i : Fin r) : C.raisingPlane hd i ∈ C.splitParabolic hd := by
  have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
  apply Submodule.mem_iSup_of_mem ⟨2 * ((r:ℝ) - i.val),by linarith⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅C.splitElement hd,C.raisingPlane hd i⁆ =
    ((2 * ((r:ℝ) - i.val) : ℝ) : ℂ) • C.raisingPlane hd i
  push_cast
  exact C.raisingPlane_eigen hd i

/-- The compact intersection is exactly the centralizer of the grading
element in the compact algebra. -/
theorem split_compact_iff {v : 𝔤} (hv : v ∈ P.k) :
    v ∈ C.splitParabolic hd ↔ ⁅C.splitElement hd,v⁆ = 0 :=
  nonnegativeAdjoint_fixed_iff_commutes (θ) _ (C.splitElement_theta hd) v
    ((cartan_compact_iff_complexTheta_fixed P v).mp hv)

end StarCoordinates

namespace DiagonalChamber
variable {C : StarCoordinates D n} (T : DiagonalChamber C x)

include T in
theorem split_spans (hd : n = 2*r + δ) (hδ : δ ≤ 1) :
    (C.splitParabolic hd).toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
  obtain ⟨U,_,_,hU,_⟩ := T.exists_plane_cayley hd hδ
  have hk : P.k.toSubmodule = Module.End.eigenspace (θ).toLinearMap 1 := by
    ext v
    rw [Module.End.mem_eigenspace_iff,one_smul]
    exact cartan_compact_iff_complexTheta_fixed P v
  rw [hk]
  exact nonnegativeAdjoint_sup_fixed_eq_top (θ) parabolic_complexTheta_involutive
    (C.splitElement hd) (C.splitElement_theta hd)
    (adjoint_real_span_of_conjugate T.cartan.h _ U _ hU (T.real_root _))

end DiagonalChamber
end ClassicalFPP.SectionEight
