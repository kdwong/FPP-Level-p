import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixConjugateScalar
import AlgebraicFPP.HermitianFactorCoefficient

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
namespace ClassicalFPP.SectionNine
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplexFactor
variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z₀" => Subalgebra.center ℂ (U M)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The infinitesimal character of the first factor is unchanged by
the compact real form, with the change of Borel taken into account.
No regularity of the infinitesimal character is used. -/
theorem hermitian_shift
    (d : M →ₗ⁅ℂ⁆ Module.End ℂ V) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v : V) (hv : H v v ≠ 0)
    (ha : ∀ X : M, ∃ a : Module.End ℂ V, a v = d X v ∧
      (∀ Y w, a (d Y w) = d Y (a w)) ∧
      ∀ x y, H (d (compactConjugation n X) x) y = H x (a y))
    (π : (Z₀) →ₐ[ℂ] U (matrixDiagonalLie n)) (hπ : IsMatrixLowerCartanProjection n π)
    (Λ : Fin n → ℝ) (hχ : HasInfinitesimalCharacter d
      (matrixShiftedCartanCharacter n π (fun i ↦ Λ i))) :
    HasInfinitesimalCharacter d
      (matrixShiftedCartanCharacter n π (fun i ↦ -(Λ i.rev : ℂ))) := by
  obtain ⟨F,hf,hs,_,hz⟩ := exists_enveloping_conjugation
    (compactConjugation n) (compactConjugation_bracket n) (compactConjugation_twice n)
  intro z x
  let z' : Z₀ := ⟨F z.val,hz z⟩
  let χ := matrixShiftedCartanCharacter n π (fun i ↦ Λ i)
  have h : star (χ z') = χ z := conjugate_central_scalar d H v hv
    (compactConjugation n) F hf hs ha z.val (χ z) (χ z') (hχ z v) (hχ z' v)
  have he := reversed_character n π hπ F hf hs z z' rfl
    (fun i ↦ (Λ i : ℂ) - matrixStandardRho n i)
  simp only [reversed_shift] at he
  rw [hχ z x]
  exact congrArg (fun t : ℂ ↦ t • x) (h.symm.trans he)

end ComplexFactor

end ClassicalFPP.SectionNine
