import ClassicalFPP.SectionFourParabolicMatrixSection
import ClassicalFPP.SectionFourMatrixRootOperators

/-! The ordering of the axes of a general linear summand of a Levi. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} (Q : ProperThetaStableParabolic P B)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] (n : ℕ)
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "ι₀" => e.toLieHom.comp (LieHom.inl ℂ (M) S)
local notation "pr" => (LieHom.fst ℂ (M) S).comp e.symm.toLieHom
local notation "I₀" => productMatrixCartanInclusion Q n e r hr
local notation "H₀" => r Q.C.positiveElement
local notation "v₀" => (fun i : Fin n ↦ ((H₀).val i i).re)
include hr

/-- The difference of two diagonal entries is a weight of the full
Cartan on the corresponding embedded matrix unit. -/
theorem matrixFactor_root_space (i j : Fin n) :
    ((ι₀) (single i j 1)).val ∈ rootSpace Q.C.h
      ((matrixDiagonalDifference n i j).comp r.toLinearMap) := by
  apply weightSpace_le_genWeightSpace
  rw [mem_weightSpace]
  intro H
  have he : (e.symm ((J) H)).1 = (r H).val := (DFunLike.congr_fun hr H).symm
  have hh : ⁅(J) H,(ι₀) (single i j 1)⁆ = (ι₀) ⁅(r H).val,single i j 1⁆ := by
    apply e.symm.injective
    change e.symm ⁅(J) H,e (single i j 1,0)⁆ = e.symm (e (⁅(r H).val,single i j 1⁆,0))
    rw [e.symm.map_lie,e.symm_apply_apply,e.symm_apply_apply]
    exact Prod.ext (congrArg (fun a : M ↦ ⁅a,single i j 1⁆) he) (lie_zero _)
  rw [matrixDiagonal_lie_single,map_smul] at hh
  exact congrArg Subtype.val hh

/-- The prescribed positive system induces a strict ordering on the
axes of every general linear direct factor, even if the Cartan
element used to specify the system has nonreal coordinates. -/
theorem matrixFactor_distinct : Function.Injective (v₀) := by
  intro i j hij
  by_contra hne
  let a := (matrixDiagonalDifference n i j).comp r.toLinearMap
  have hn : genWeightSpace (ℂ ⊗[ℝ] g) (a : Q.C.h → ℂ) ≠ ⊥ := by
    have h := matrixFactor_root_space Q n e r hr i j
    intro hz
    change ((ι₀) (single i j 1)).val ∈ genWeightSpace (ℂ ⊗[ℝ] g) (a : Q.C.h → ℂ) at h
    rw [hz,LieSubmodule.mem_bot] at h
    have h₁ : e (single i j 1,0) = 0 := Subtype.ext h
    have h₂ : (single i j 1 : M) = 0 :=
      congrArg Prod.fst (e.injective (h₁.trans e.map_zero.symm))
    have h₃ := congrFun (congrFun h₂ i) j
    simpa using h₃
  have hb : ¬ (⟨a,hn⟩ : Weight ℂ Q.C.h (ℂ ⊗[ℝ] g)).IsZero := by
    intro h
    have h₀ : matrixDiagonalDifference n i j (r ((I₀) (matrixCoroot n i j))) = 0 :=
      congrFun h ((I₀) (matrixCoroot n i j))
    have hx : r ((I₀) (matrixCoroot n i j)) = matrixCoroot n i j :=
      DFunLike.congr_fun (productMatrixCartanInclusion_projection Q n e r hr) _
    rw [hx,matrixDiagonalDifference_coroot n i j hne] at h₀
    norm_num at h₀
  have h := Q.C.regular ⟨⟨a,hn⟩,by simpa [LieSubalgebra.root] using hb⟩
  apply h
  change ((H₀).val i i - (H₀).val j j).re = 0
  exact (Complex.sub_re ..).trans (sub_eq_zero.mpr hij)

end SectionFour

end ClassicalFPP
