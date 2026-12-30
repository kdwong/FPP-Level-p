import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixInfinitesimalProjection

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

/-- A highest coefficient, as a functional on the enveloping algebra. -/
theorem exists_matrix_coefficient (η : Fin n → ℂ) :
    ∃ f : Module.Dual ℂ (U M), f 1 = 1 ∧
      (∀ (H : matrixDiagonalLie n) u,
        f (ι₀ H.val * u) = matrixRowWeight n η H * f u) ∧
      ∀ (X : matrixLowerStrictLie n) u, f (ι₀ X.val * u) = 0 := by
  let v := compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1
  obtain ⟨l,hl,hw,hn⟩ := matrixVerma_highest_coefficient n η
  let f : Module.Dual ℂ (U M) :=
    { toFun := fun u ↦ l (u • v)
      map_add' := fun u w ↦ by rw [add_smul,map_add]
      map_smul' := fun t u ↦ by rw [smul_assoc,map_smul]; rfl }
  refine ⟨f,?_,?_,?_⟩
  · change l ((1 : U M) • v) = 1
    rw [one_smul]
    exact hl
  · intro H u
    change l ((ι₀ H.val * u) • v) = matrixRowWeight n η H * l (u • v)
    rw [mul_smul]
    exact hw H _
  · intro X u
    change l ((ι₀ X.val * u) • v) = 0
    rw [mul_smul]
    exact hn X _

/-- Only the Cartan equations and vanishing under the lower radical
enter the computation on a central element. -/
theorem matrix_coefficient_on_center (η : Fin n → ℂ) (f : Module.Dual ℂ (U M))
    (hf : f 1 = 1) (hw : ∀ (H : matrixDiagonalLie n) u,
      f (ι₀ H.val * u) = matrixRowWeight n η H * f u)
    (hn : ∀ (X : matrixLowerStrictLie n) u, f (ι₀ X.val * u) = 0)
    (π : (Z₀) →ₐ[ℂ] U (matrixDiagonalLie n)) (hπ : IsMatrixLowerCartanProjection n π)
    (z : Z₀) : f z.val = matrixCartanEvaluation n η (π z) := by
  have hspan : Submodule.span ℂ {u : U M | ∃ (X : matrixLowerStrictLie n) (w : U M),
      u = ι₀ X.val * w} ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,u,rfl⟩
    exact hn X u
  have hz := LinearMap.mem_ker.mp (hspan (hπ z))
  rw [map_sub, sub_eq_zero] at hz
  let j := inc (matrixDiagonalLie n).incl
  let φ := matrixCartanEvaluation n η
  have h (b : U (matrixDiagonalLie n)) (u : U M) : f (j b * u) = φ b * f u := by
    induction b using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing u with
    | «ι» H =>
      dsimp only [j,φ,matrixCartanEvaluation]
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hw H u
    | algebraMap t =>
      rw [j.commutes,φ.commutes,← Algebra.smul_def,map_smul]
      rfl
    | add x y hx hy => rw [map_add,add_mul,map_add,hx,hy,map_add,add_mul]
    | mul x y hx hy => rw [map_mul j x y,mul_assoc,hx,hy,map_mul φ x y,mul_assoc]
  rw [hz]
  simpa only [mul_one,hf] using h (π z) 1

end ComplexFactor

end ClassicalFPP.SectionNine
