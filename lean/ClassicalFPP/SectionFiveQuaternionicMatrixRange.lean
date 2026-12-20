import ClassicalFPP.SectionFiveQuaternionicMatrix
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The image is precisely the unitary symplectic group, in every compact rank. -/

noncomputable section
open scoped Quaternion InnerProductSpace
open Matrix

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "𝔈" => (Fin d ⊕ Fin d → ℂ)
local notation "C" => endQuaternionCoordinates d

theorem unitary_symplectic_preserves_forms (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ)
    (hu : M ∈ Matrix.unitaryGroup (Fin d ⊕ Fin d) ℂ)
    (hs : M ∈ Matrix.symplecticGroup (Fin d) ℂ) (z w : 𝔈) :
    star (M.mulVec z) ⬝ᵥ M.mulVec w = star z ⬝ᵥ w ∧
      M.mulVec z ⬝ᵥ (Matrix.J (Fin d) ℂ).mulVec (M.mulVec w) =
        z ⬝ᵥ (Matrix.J (Fin d) ℂ).mulVec w := by
  have hU : M.conjTranspose * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hS := SymplecticGroup.mem_iff'.mp hs
  constructor
  · rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  · calc
      M.mulVec z ⬝ᵥ (Matrix.J (Fin d) ℂ).mulVec (M.mulVec w) =
          z ⬝ᵥ (M.transpose * Matrix.J (Fin d) ℂ * M).mulVec w := by
        symm
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      _ = _ := by rw [hS]

theorem exists_endQuaternionMatrix_iff
    (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) :
    (∃ A : endQuaternionUnitaryGroup d, endQuaternionMatrix d A = M) ↔
      M ∈ Matrix.unitaryGroup (Fin d ⊕ Fin d) ℂ ∧ M ∈ Matrix.symplecticGroup (Fin d) ℂ := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨endQuaternionMatrix_mem_unitary A, endQuaternionMatrix_mem_symplectic A⟩
  · rintro ⟨hu, hs⟩
    let T : E ≃ₗ[ℝ] 𝔈 := endQuaternionTuple.toLinearEquiv.trans ((C).restrictScalars ℝ)
    let m := Matrix.UnitaryGroup.toLinearEquiv (⟨M, hu⟩ : Matrix.unitaryGroup (Fin d ⊕ Fin d) ℂ)
    let f : E ≃ₗ[ℝ] E := T.trans ((m.restrictScalars ℝ).trans T.symm)
    have hc (v : E) : C (endQuaternionTuple (f v)) = M.mulVec (C (endQuaternionTuple v)) := by
      change T (T.symm (m (T v))) = m (T v)
      exact T.apply_symm_apply _
    have hH (v w : E) : endQuaternionHermitian (f v) (f w) = endQuaternionHermitian v w := by
      apply quaternionComplexCoordinates.injective
      have hL := endQuaternionCoordinates_hermitian (endQuaternionTuple (f v)) (endQuaternionTuple (f w))
      have hR := endQuaternionCoordinates_hermitian (endQuaternionTuple v) (endQuaternionTuple w)
      simp only [LinearIsometryEquiv.symm_apply_apply] at hL hR
      rw [hL, hR, hc, hc]
      have h := unitary_symplectic_preserves_forms M hu hs (C (endQuaternionTuple v)) (C (endQuaternionTuple w))
      exact Prod.ext h.1 (congrArg Neg.neg h.2)
    let A : E ≃ₗᵢ[ℝ] E :=
      { f with
        norm_map' := by
          intro v
          have h := congrArg (fun q : ℍ ↦ q.re) (hH v v)
          rw [endQuaternionHermitian_re, endQuaternionHermitian_re] at h
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            (by simpa only [real_inner_self_eq_norm_sq] using h) }
    have hA (q : ℍ) (v : E) : A (endQuaternionScalarRight q v) = endQuaternionScalarRight q (A v) := by
      apply ext_inner_right ℝ
      intro w
      obtain ⟨u, rfl⟩ := A.surjective w
      rw [← endQuaternionHermitian_re, ← endQuaternionHermitian_re]
      apply congrArg (fun q : ℍ ↦ q.re)
      exact (hH (endQuaternionScalarRight q v) u).trans
        ((endQuaternionHermitian_right q v u).trans
          ((congrArg (fun t : ℍ ↦ star q * t) (hH v u).symm).trans
            (endQuaternionHermitian_right q (A v) (A u)).symm))
    let B : endQuaternionUnitaryGroup d := ⟨A, hA⟩
    refine ⟨B, Matrix.ext_iff_mulVec.mpr ?_⟩
    intro z
    rw [endQuaternionMatrix_mulVec]
    change C (endQuaternionTuple (f (endQuaternionTuple.symm ((C).symm z)))) = M.mulVec z
    rw [hc, LinearIsometryEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem mem_endQuaternionSymplectic_range_iff (M : Matrix.symplecticGroup (Fin d) ℂ) :
    M ∈ (endQuaternionSymplecticHom d).range ↔
      M.val ∈ Matrix.unitaryGroup (Fin d ⊕ Fin d) ℂ := by
  constructor
  · rintro ⟨A, rfl⟩
    exact endQuaternionMatrix_mem_unitary A
  · intro hu
    obtain ⟨A, hA⟩ := (exists_endQuaternionMatrix_iff M.val).mpr ⟨hu, M.property⟩
    exact ⟨A, Subtype.ext hA⟩

def endQuaternionCompactMatrixEquiv (d : ℕ) : endQuaternionUnitaryGroup d ≃*
    (endQuaternionSymplecticHom d).range :=
  MonoidHom.ofInjective (f := endQuaternionSymplecticHom d)
    (fun _ _ h ↦ endQuaternionMatrix_injective (congrArg Subtype.val h))

end ClassicalFPP.SectionFive
