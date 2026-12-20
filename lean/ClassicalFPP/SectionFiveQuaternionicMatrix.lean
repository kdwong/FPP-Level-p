import ClassicalFPP.SectionFiveQuaternionicCoordinates
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The actual quaternionic compact group acts faithfully by unitary symplectic matrices. -/

noncomputable section
open scoped Quaternion
open Matrix

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "W" => PiLp 2 (fun _ : Fin d ↦ ℍ)
local notation "𝔈" => (Fin d ⊕ Fin d → ℂ)
local notation "K" => endQuaternionUnitaryGroup d
local notation "C" => endQuaternionCoordinates d

def endQuaternionMatrix (d : ℕ) : endQuaternionUnitaryGroup d →*
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    ((endQuaternionCoordinates d).conjRingEquiv.toMonoidHom.comp
      (endQuaternionComplexDefiningRepresentation.comp
        (MonoidHom.inl (endQuaternionUnitaryGroup d) (unitary ℍ))))

theorem endQuaternionMatrix_mulVec (A : K) (z : 𝔈) :
    (endQuaternionMatrix d A).mulVec z =
      C (endQuaternionComplexDefiningRepresentation (A, 1) ((C).symm z)) := by
  change (LinearMap.toMatrix' ((C).conjRingEquiv
    (endQuaternionComplexDefiningRepresentation (A, 1)))).mulVec z = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem endQuaternionMatrix_preserves_forms (A : K) (z w : 𝔈) :
    star ((endQuaternionMatrix d A).mulVec z) ⬝ᵥ (endQuaternionMatrix d A).mulVec w = star z ⬝ᵥ w ∧
    (endQuaternionMatrix d A).mulVec z ⬝ᵥ (Matrix.J (Fin d) ℂ).mulVec
      ((endQuaternionMatrix d A).mulVec w) = z ⬝ᵥ (Matrix.J (Fin d) ℂ).mulVec w := by
  let u := (C).symm z
  let v := (C).symm w
  let a := endQuaternionComplexDefiningRepresentation (A, 1)
  have hH : endQuaternionHermitian (endQuaternionTuple.symm (a u)) (endQuaternionTuple.symm (a v)) =
      endQuaternionHermitian (endQuaternionTuple.symm u) (endQuaternionTuple.symm v) := by
    change endQuaternionHermitian
      (endQuaternionTuple.symm (endQuaternionTuple (A.val (endQuaternionTuple.symm u))))
      (endQuaternionTuple.symm (endQuaternionTuple (A.val (endQuaternionTuple.symm v)))) = _
    simp only [LinearIsometryEquiv.symm_apply_apply]
    exact endQuaternionHermitian_invariant A _ _
  have h := congrArg quaternionComplexCoordinates hH
  rw [endQuaternionCoordinates_hermitian, endQuaternionCoordinates_hermitian] at h
  have hez : C (a u) = (endQuaternionMatrix d A).mulVec z := (endQuaternionMatrix_mulVec A z).symm
  have hew : C (a v) = (endQuaternionMatrix d A).mulVec w := (endQuaternionMatrix_mulVec A w).symm
  rw [hez, hew] at h
  change (_, _) = (_, _) at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨by simpa only [u, v, LinearEquiv.apply_symm_apply] using h1,
    neg_injective (by simpa only [u, v, LinearEquiv.apply_symm_apply] using h2)⟩

theorem endQuaternionMatrix_mem_unitary (A : K) :
    endQuaternionMatrix d A ∈ Matrix.unitaryGroup (Fin d ⊕ Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  have h := (endQuaternionMatrix_preserves_forms A (Pi.single i 1) (Pi.single j 1)).1
  have hb : star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single j 1 = (1 : Matrix _ _ ℂ) i j := by
    rw [dotProduct_single_one]
    by_cases hij : i = j <;> simp [Pi.star_apply, Pi.single_apply, hij, Ne.symm, Matrix.one_apply]
  change star ((endQuaternionMatrix d A).col i) ⬝ᵥ (endQuaternionMatrix d A).col j = _
  have hh : star ((endQuaternionMatrix d A).col i) ⬝ᵥ (endQuaternionMatrix d A).col j =
      star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single j 1 := by
    simpa only [Matrix.mulVec_single_one] using h
  exact hh.trans hb

theorem endQuaternionMatrix_mem_symplectic (A : K) :
    endQuaternionMatrix d A ∈ Matrix.symplecticGroup (Fin d) ℂ := by
  apply SymplecticGroup.mem_iff'.mpr
  let M := endQuaternionMatrix d A
  have hB (z w : 𝔈) : z ⬝ᵥ (M.transpose * Matrix.J (Fin d) ℂ * M).mulVec w =
      z ⬝ᵥ (Matrix.J (Fin d) ℂ).mulVec w := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    exact (endQuaternionMatrix_preserves_forms A z w).2
  ext i j
  simpa only [Matrix.mulVec_single_one, single_one_dotProduct, M, Matrix.col, Matrix.transpose_apply] using
    hB (Pi.single i 1) (Pi.single j 1)

def endQuaternionSymplecticHom (d : ℕ) : endQuaternionUnitaryGroup d →*
    Matrix.symplecticGroup (Fin d) ℂ :=
  (endQuaternionMatrix d).codRestrict _ endQuaternionMatrix_mem_symplectic

theorem endQuaternionMatrix_injective : Function.Injective (endQuaternionMatrix d) := by
  intro A B h
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro v
  apply endQuaternionTuple.injective
  apply (endQuaternionCoordinates d).injective
  have he := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ ↦
    M.mulVec (C (endQuaternionTuple v))) h
  simp only [endQuaternionMatrix_mulVec, LinearEquiv.symm_apply_apply] at he
  change C (endQuaternionTuple (A.val (endQuaternionTuple.symm (endQuaternionTuple v)))) =
    C (endQuaternionTuple (B.val (endQuaternionTuple.symm (endQuaternionTuple v)))) at he
  simpa only [LinearIsometryEquiv.symm_apply_apply] using he

end ClassicalFPP.SectionFive
