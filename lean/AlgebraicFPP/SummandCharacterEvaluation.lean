import AlgebraicFPP.SummandCentralOperator
import ClassicalFPP.MatrixDiagonalCharacter
import ClassicalFPP.SectionFourMatrixShiftedCharacter

/-! The full matrix central character from an evaluation on the lower Borel. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV
open UniversalEnvelopingAlgebra
variable {l g V : Type} [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The Cartan projection computes the full central character of one
matrix summand from an evaluation functional which detects commuting
endomorphisms. The other summands are unrestricted. -/
theorem summand_character_of_evaluation (j : (M) →ₗ⁅ℂ⁆ l)
    (hj : ∀ X : l, ∃ Y : M, ∀ a, ⁅j a,X - j Y⁆ = 0)
    (f : Module.Dual ℂ V)
    (hsep : ∀ T : Module.End ℂ V, (∀ X v, T (ρ X v) = ρ X (T v)) →
      (∀ v, f (T v) = 0) → T = 0)
    (Λ : Fin n → ℂ)
    (hw : ∀ (H : matrixDiagonalLie n) v, f (ρ (j H.val) v) =
      matrixRowWeight n (fun i ↦ Λ i - matrixStandardRho n i) H * f v)
    (hn : ∀ (X : matrixLowerStrictLie n) v, f (ρ (j X.val) v) = 0) :
    HasInfinitesimalCharacter (ρ.comp j)
      (matrixShiftedCartanCharacter n (lowerCartanProjection n) Λ) := by
  let d := ρ.comp j
  let ξ := matrixRowWeight n (fun i ↦ Λ i - matrixStandardRho n i)
  let χ := matrixShiftedCartanCharacter n (lowerCartanProjection n) Λ
  intro z v
  let a := lift ℂ d z.val
  have h : a - χ z • (LinearMap.id : Module.End ℂ V) = 0 := by
    apply hsep
    · intro X w
      change a (ρ X w) - χ z • ρ X w = ρ X (a w - χ z • w)
      rw [map_sub,map_smul]
      exact congrArg (fun u ↦ u - χ z • ρ X w) (factor_operator_commutes ρ j hj z X w)
    intro w
    have hz := radical_functional_enveloping d f (matrixLowerStrictLie n).incl hn
      _ (lowerCartanProjection_spec n z) w
    rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at hz
    change f (lift ℂ d z.val w - χ z • w) = 0
    rw [map_sub,map_smul,smul_eq_mul,hz,
      cartan_functional_enveloping d f (matrixDiagonalLie n).incl ξ hw,sub_eq_zero]
    unfold ξ
    rw [← matrixCartanEvaluation_eq]
    rfl
  exact LinearMap.congr_fun (sub_eq_zero.mp h) v

end SectionFour

end ClassicalFPP
