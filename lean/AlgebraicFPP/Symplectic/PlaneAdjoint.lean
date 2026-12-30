import ClassicalFPP.SectionFourPlaneNilpotentCoordinates
import ClassicalFPP.SectionFourLemma47PlanePointSeparation
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.EnvelopingCoaction

/-! The rational orthogonal action on the traceless plane Lie algebra. -/

noncomputable section
open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "Q" => planeOrthogonalIsotropicForm


theorem planeLie_center : LieAlgebra.center ℂ planeLie = ⊥ := by
  apply eq_bot_iff.mpr
  intro X hX
  change X = 0
  have hc : ∀ Y : planeLie, ⁅Y, X⁆ = 0 := hX
  have ht : X.val 0 0 + X.val 1 1 = 0 := by
    simpa only [Matrix.trace_fin_two] using (show Matrix.trace X.val = 0 from X.property)
  let A : planeLie := ⟨!![1,0;0,-1], by
    change Matrix.trace (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace_fin_two]⟩
  let E : planeLie := ⟨!![0,1;0,0], by
    change Matrix.trace (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace_fin_two]⟩
  have h (Y : planeLie) (i j : Fin 2) : (Y.val * X.val - X.val * Y.val) i j = 0 :=
    congrArg (fun Z : planeLie ↦ Z.val i j) (hc Y)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at h
  have h₁ : X.val 0 1 - -(X.val 0 1) = 0 := by
    simpa [A] using h A 0 1
  have h₂ : -X.val 1 0 - X.val 1 0 = 0 := by
    simpa [A] using h A 1 0
  have h₃ : X.val 1 1 - X.val 0 0 = 0 := by
    simpa [E] using h E 0 1
  apply Subtype.ext
  change X.val = 0
  ext i j
  fin_cases i <;> fin_cases j
  · change X.val 0 0 = 0
    linear_combination (ht - h₃) / 2
  · change X.val 0 1 = 0
    linear_combination h₁ / 2
  · change X.val 1 0 = 0
    linear_combination -h₂ / 2
  · change X.val 1 1 = 0
    linear_combination (ht + h₃) / 2

private theorem conj_lie (a b X Y : Matrix (Fin 2) (Fin 2) ℂ) (hba : b * a = 1) :
    a * (X * Y - Y * X) * b =
      (a * X * b) * (a * Y * b) - (a * Y * b) * (a * X * b) := by
  have hm (P Q' : Matrix (Fin 2) (Fin 2) ℂ) :
      (a * P * b) * (a * Q' * b) = a * (P * Q') * b := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc b a, hba, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, hm X Y, hm Y X]

private theorem isotropic_lie (X Y : planeLie) :
    planeIsotropicLieMatrix ⁅X,Y⁆ = ⁅planeIsotropicLieMatrix X,planeIsotropicLieMatrix Y⁆ :=
  conj_lie planeIsotropicChangeInverse planeIsotropicChange X.val Y.val
    (mul_eq_one_comm.mp planeIsotropicChange_inverse_mul)

local notation "J" => (Q).map (algebraMap ℂ O)
local notation "N" => (J) * (M).transpose * (J)

private theorem inverse_eq : (N) * (M) = 1 := by
  have e : (M) * (J) * (M).transpose = (J) := bilinearStabilizerGenericMatrix_preserves (Q)
  apply mul_eq_one_comm.mp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e]
  have hj : (J) = (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) O) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeOrthogonalIsotropicForm] <;>
      first | exact map_zero (algebraMap ℂ O) | exact map_one (algebraMap ℂ O)
  rw [hj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem planeOrthogonalAdjoint_lie (p : O →ₐ[ℂ] ℂ) (X Y : planeLie) :
    atPoint p planeOrthogonalAdjoint ⁅X,Y⁆ =
      ⁅atPoint p planeOrthogonalAdjoint X,atPoint p planeOrthogonalAdjoint Y⁆ := by
  let f : Matrix (Fin 2) (Fin 2) O →+* Matrix (Fin 2) (Fin 2) ℂ := p.toRingHom.mapMatrix
  have hm (Z : planeLie) :
      planeIsotropicLieMatrix (atPoint p planeOrthogonalAdjoint Z) =
        f (M) * planeIsotropicLieMatrix Z * f (N) := by
    change planeIsotropicLieMatrix
      (LinearMap.tensorComponent p.toLinearMap (planeOrthogonalAdjoint.coact Z)) = _
    rw [matrixScalarExtension_contraction, planeOrthogonalAdjoint_isotropic_matrix]
    change f ((M) * (planeIsotropicLieMatrix Z).map (algebraMap ℂ O) * (N)) = _
    rw [map_mul,map_mul]
    have he : f ((planeIsotropicLieMatrix Z).map (algebraMap ℂ O)) =
        planeIsotropicLieMatrix Z := by
      ext i j
      exact p.commutes _
    rw [he]
  apply planeIsotropicLieMatrix_injective
  rw [hm,isotropic_lie,isotropic_lie,hm,hm]
  exact conj_lie _ _ _ _ (by rw [← map_mul, inverse_eq, map_one])

theorem planeOrthogonalAdjoint_bracket :
    EnvelopingCoaction.PreservesBracket planeOrthogonalAdjoint := by
  letI := planeOrthogonalAdjoint
  letI := tensor ℂ O planeLie planeLie
  let L := TensorProduct.lift (LieAlgebra.ad ℂ planeLie).toLinearMap
  have h : (L.rTensor O).comp (tensor ℂ O planeLie planeLie).coact =
      planeOrthogonalAdjoint.coact.comp L := by
    apply colinear_of_algebraicPoints planeOrthogonalAlgebraicPointsSeparate
      (c := tensor ℂ O planeLie planeLie) (d := planeOrthogonalAdjoint) L
    intro p z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul X Y =>
      rw [atPoint_tensor p planeOrthogonalAdjoint planeOrthogonalAdjoint X Y]
      exact (planeOrthogonalAdjoint_lie p X Y).symm
  intro X Y
  have he := (LinearMap.congr_fun h (X ⊗ₜ[ℂ] Y)).symm
  rw [LinearMap.comp_apply,LinearMap.comp_apply,tensor_coact,tensorCoact_tmul] at he
  exact he

end ClassicalFPP.SectionFour.RealPlane
