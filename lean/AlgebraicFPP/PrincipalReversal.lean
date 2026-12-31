import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalConstant
import AlgebraicFPP.PlaneSplitMatrices

/-! Conjugacy to the opposite throughout a face of a split Cartan. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven.SignedOrder OrdinaryInduction
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
    {R : MatrixResolution ι J} {d c : ι → ℝ} {X Y : Matrix J J ℂ}

namespace MatrixResolution.Grading

theorem anti_block (hX : R.Grading X d) (i j : ι) (T : Matrix J J ℂ) :
    R.block i j (X * T + T * X) = ((d i+d j : ℝ):ℂ) • R.block i j T := by
  rw [map_add,block_apply,block_apply,block_apply,
    ← Matrix.mul_assoc (R.e i) X, hX.right,Matrix.smul_mul,Matrix.smul_mul,
    ← Matrix.mul_assoc (R.e i) T X,Matrix.mul_assoc _ X (R.e j),hX.left,Matrix.mul_smul,
    Complex.ofReal_add,add_smul]

theorem anticommutes (hX : R.Grading X d) (hY : R.Grading Y c)
    (he : ∀ i j, d i + d j = 0 → c i + c j = 0) (T : Matrix J J ℂ)
    (hT : -X * T = T * X) : -Y * T = T * Y := by
  have ha : X * T + T * X = 0 := by rw [← hT,neg_mul,add_neg_cancel]
  suffices hb : Y * T + T * Y = 0 by rw [neg_mul,← neg_eq_iff_add_eq_zero.mpr hb]
  apply R.ext_block
  intro i j
  rw [hY.anti_block,map_zero]
  by_cases h : d i + d j = 0
  · rw [he i j h,Complex.ofReal_zero,zero_smul]
  have hh := hX.anti_block i j T
  rw [ha,map_zero] at hh
  rw [(smul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr h),smul_zero]

end MatrixResolution.Grading
end ClassicalFPP

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u

variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]


namespace SplitMatrices
open SectionSeven.SignedOrder

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem reverse (F : SplitMatrices P r J) (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) {x y : Fin r → ℝ}
    (hx : atPoint k P.adjoint (F.H x) = -F.H x)
    (he : ∀ i j, eigenvalue x i + eigenvalue x j = 0 → eigenvalue y i + eigenvalue y j = 0) :
    atPoint k P.adjoint (F.H y) = -F.H y := by
  obtain ⟨T,hT⟩ := F.adjoint k
  have h := hT (F.H x)
  rw [hx,map_neg] at h
  have hh := (F.axes x).anticommutes (F.axes y) he T.val h
  apply F.faithful
  calc
    _ = F.L (atPoint k P.adjoint (F.H y)) * T.val * T.inv := by rw [mul_assoc,T.val_inv,mul_one]
    _ = F.L (-F.H y) := by rw [hT,← hh,mul_assoc,T.val_inv,mul_one,map_neg]

#print axioms reverse
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
