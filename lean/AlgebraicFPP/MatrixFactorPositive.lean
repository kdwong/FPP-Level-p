import AlgebraicFPP.MatrixFactorRoots
import AlgebraicFPP.Symplectic.PositiveFactorMap

/-! Restriction of the positive roots to the ordered general linear summand. -/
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

/-- In increasing order of the real parts of the diagonal entries,
the positive root spaces on the factor form the strictly lower
triangular Lie algebra. -/
theorem matrixFactor_lower (hv : StrictMono (v₀)) (X : matrixLowerStrictLie n) :
    (ι₀) X.val ∈ Q.leviPositiveRootSubalgebra := by
  let R := Q.leviPositiveRootSubalgebra.toSubmodule.comap
    ((ι₀).toLinearMap.comp (matrixLowerStrictLie n).incl.toLinearMap)
  have hs : Submodule.span ℂ (Set.range (matrixLowerBasis n)) ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    let a := (matrixDiagonalDifference n b.val.1 b.val.2).comp r.toLinearMap
    have ha : 0 < (a Q.C.positiveElement).re := by
      change 0 < ((H₀).val b.val.1 b.val.1 - (H₀).val b.val.2 b.val.2).re
      rw [Complex.sub_re]
      exact sub_pos.mpr (hv b.property)
    change ((ι₀) (matrixLowerBasis n b).val).val ∈
      positiveRootSubalgebra Q.C.h Q.C.positiveElement
    rw [matrixLowerBasis_single]
    exact LieSubmodule.mem_iSup_of_mem a (LieSubmodule.mem_iSup_of_mem ha
      (matrixFactor_root_space Q n e r hr _ _))
  rw [(matrixLowerBasis n).span_eq] at hs
  exact hs (Submodule.mem_top)

/-- The projection kills every entry outside this same triangle. -/
theorem matrixFactor_positive (hv : StrictMono (v₀)) (X : Q.leviPositiveRootSubalgebra) :
    (pr) X.val ∈ matrixLowerStrictLie n := by
  refine PolarRestriction.positive_span Q
    ((matrixLowerStrictLie n).toSubmodule.comap (pr).toLinearMap) ?_ X
  intro χ Y hy hp i j hij
  change (pr) Y i j = 0
  by_contra hn
  have h := congrArg (pr) (hy Q.C.positiveElement)
  have he : (pr) ((J) Q.C.positiveElement) = (H₀).val :=
    (DFunLike.congr_fun hr Q.C.positiveElement).symm
  rw [LieHom.map_lie,map_smul,he] at h
  have hh : (H₀).val i i - (H₀).val j j = χ Q.C.positiveElement := by
    apply mul_right_cancel₀ hn
    let u := (H₀).val.diag
    have hu : (H₀).val = diagonal u := (H₀).property.diagonal_diag.symm
    rw [hu] at h
    have hf := congrFun (congrFun h i) j
    simpa only [Ring.lie_def,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,
      smul_eq_mul,sub_mul,mul_comm ((pr) Y i j),u,diag_apply] using hf
  rw [← hh,Complex.sub_re] at hp
  exact (hv.monotone hij).not_gt (sub_pos.mp hp)

end SectionFour

end ClassicalFPP
