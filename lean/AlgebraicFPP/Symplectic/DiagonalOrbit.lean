import AlgebraicFPP.Symplectic.CompactOrbit
import AlgebraicFPP.Symplectic.PieriHighest

/-! Integration of an integral diagonal weight on the defining compact group. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

open private diagonal_deriv from AlgebraicFPP.Symplectic.PieriHighest

private theorem diagonal_mul_curve (x : Fin n → ℂ) (t s : ℝ) :
    compactDiagonalCurve x (t + s) = compactDiagonalCurve x t * compactDiagonalCurve x s := by
  apply Units.ext
  change diagonal (fun i ↦ Complex.exp (((t + s : ℝ) : ℂ) * x i)) =
    diagonal (fun i ↦ Complex.exp ((t : ℂ) * x i)) * diagonal (fun i ↦ Complex.exp ((s : ℂ) * x i))
  rw [diagonal_mul_diagonal]
  simp only [Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem character_add (a : Fin n → ℤ) (x : Fin n → ℂ) (t s : ℝ) :
    exponentialIntegerCharacter a x (t + s) =
      exponentialIntegerCharacter a x t * exponentialIntegerCharacter a x s := by
  simp only [exponentialIntegerCharacter_eq,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem orbit_diagonal {m : ℕ} (c : RationalRepresentation A[n] (V[m]))
    (a : Fin n → ℤ) (v : V[m])
    (hd : ∀ x, originalCompactMatrixAction n c (diagonal x) v = (∑ i, (a i : ℂ) * x i) • v)
    (g : G[n]) (z : Fin n → ℂˣ) (hg : g.val = diagonal (fun i ↦ (z i : ℂ))) :
    act c g v = (∏ i, (z i : ℂ) ^ a i) • v := by
  let x (i : Fin n) := Complex.log (z i : ℂ)
  let f (t : ℝ) := exponentialIntegerCharacter a (-x) t • act c (compactDiagonalCurve x t) v
  have h₀ : HasDerivAt f 0 0 := by
    have h := nativeCompactCurve_orbit_hasDerivAt n _ (compactDiagonalCurve_smooth x)
      (compactDiagonalCurve_zero x) _ (diagonal_deriv x) c v
    change HasDerivAt (fun t ↦ act c (compactDiagonalCurve x t) v) _ _ at h
    rw [hd] at h
    have he := (hasDerivAt_exponentialIntegerCharacter a (-x)).smul h
    simpa only [f,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,compactDiagonalCurve_zero,act_one,
      exponentialIntegerCharacter_zero,one_smul,neg_smul,neg_add_cancel,add_neg_cancel] using! he
  have hf : f 1 = f 0 := by
    apply constant_on_translates
    intro t
    refine ⟨f,exponentialIntegerCharacter a (-x) t • act c (compactDiagonalCurve x t),h₀,?_⟩
    intro s
    unfold f
    rw [character_add,diagonal_mul_curve,act_mul,LinearMap.smul_apply,map_smul,smul_smul]
  have he : compactDiagonalCurve x 1 = g := by
    apply Units.ext
    rw [hg]
    change diagonal (fun i ↦ Complex.exp (((1 : ℝ) : ℂ) * x i)) = _
    simp [x,Complex.exp_log]
  have hz : exponentialIntegerCharacter a x 1 = ∏ i, (z i : ℂ) ^ a i := by
    simp [exponentialIntegerCharacter,x,Complex.exp_log]
  have hinv : exponentialIntegerCharacter a x 1 * exponentialIntegerCharacter a (-x) 1 = 1 := by
    rw [exponentialIntegerCharacter_eq,exponentialIntegerCharacter_eq,← Complex.exp_add]
    simp
  unfold f at hf
  rw [he,compactDiagonalCurve_zero,act_one,exponentialIntegerCharacter_zero,one_smul] at hf
  have hf' := congrArg (fun u ↦ exponentialIntegerCharacter a x 1 • u) hf
  rwa [smul_smul,hinv,one_smul,hz] at hf'

end ClassicalFPP.UnitaryPieri
