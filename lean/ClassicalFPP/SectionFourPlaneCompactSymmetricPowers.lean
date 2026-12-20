import ClassicalFPP.SectionFourPlaneCompactLie
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Symmetric powers of the defining action of the actual compact group. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

private local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_mul.contMDiff⟩

/-- The defining complex representation of the original special orthogonal group. -/
def planeDefiningRepresentation : Representation ℂ planeCompactGroup (Fin 3 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Mat ≃ₐ[ℂ] Module.End ℂ (Fin 3 → ℂ)).toAlgHom.toMonoidHom.comp
    planeCompactMatrix

theorem planeDefiningRepresentation_smooth :
    IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel))
      inferInstance planeDefiningRepresentation := by
  apply (isSmoothFiniteRepresentation_iff_contMDiff inferInstance
    planeDefiningRepresentation (LinearEquiv.refl ℂ (Fin 3 → ℂ))).mpr
  intro v
  apply contMDiff_pi_space.mpr
  intro i
  change ContMDiff 𝓘(ℝ, planeCompactRealModel) 𝓘(ℝ, ℂ) ∞
    (fun g : planeCompactGroup ↦ ∑ j : Fin 3, planeCompactMatrix g i j * v j)
  apply contMDiff_finsetSum
  intro j _
  let e : Mat →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj i : Mat →L[ℝ] (Fin 3 → ℂ))
  have hentry : ContMDiff 𝓘(ℝ, planeCompactRealModel) 𝓘(ℝ, ℂ) ∞
      (fun g : planeCompactGroup ↦ planeCompactMatrix g i j) := by
    exact e.contMDiff.comp planeCompactMatrix_smooth
  exact hentry.mul contMDiff_const

/-- The symmetric power of the defining representation is an action of the
actual compact group, with the expected formula on pure symmetric tensors. -/
theorem exists_planeSymmetricPowerRepresentation (k : ℕ) :
    ∃ R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)),
      ∀ g (x : Fin k → (Fin 3 → ℂ)),
        R g (SymmetricPower.tprod ℂ x) =
          SymmetricPower.tprod ℂ (planeDefiningRepresentation g ∘ x) :=
  exists_symmetricPower_representation planeDefiningRepresentation k

/-- Every symmetric power of the defining action is a smooth finite-dimensional
representation of the original special orthogonal group. -/
theorem exists_planeSmoothSymmetricPowerRepresentation (k : ℕ) :
    ∃ R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)),
      ∃ h : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)),
        IsSmoothFiniteRepresentation (I := 𝓘(ℝ, planeCompactRealModel)) h R ∧
          ∀ g (x : Fin k → (Fin 3 → ℂ)),
            R g (SymmetricPower.tprod ℂ x) =
              SymmetricPower.tprod ℂ (planeDefiningRepresentation g ∘ x) := by
  obtain ⟨R, hR⟩ := exists_planeSymmetricPowerRepresentation k
  obtain ⟨h, hs⟩ := isSmoothFiniteRepresentation_symmetricPower
    planeDefiningRepresentation k inferInstance planeDefiningRepresentation_smooth R hR
  exact ⟨R, h, hs, hR⟩

end ClassicalFPP.SectionFour.RealPlane
