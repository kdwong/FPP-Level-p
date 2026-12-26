import ClassicalFPP.SectionFiveQuaternionicCutoffParameters
import ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints
import ClassicalFPP.SectionFiveQuaternionicProductCoordinateExt
import ClassicalFPP.SymplecticCutoffAssembly

/-! The original compact product evaluated on the complete cutoff factors. -/

noncomputable section
open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (p₀ q₀ p₁ q₁ : ℕ)
local notation "B" => quaternionicCutoffParameterAlgebra p₀ q₀ p₁ q₁

def quaternionicCutoffParameterRetainedLeft : Matrix.symplecticGroup (Fin p₀) B :=
  quaternionicCompactLeftPoint p₀ q₀ (quaternionicCutoffParameterConstants p₀ q₀ p₁ q₁)

def quaternionicCutoffParameterRetainedRight : Matrix.symplecticGroup (Fin q₀) B :=
  quaternionicCompactRightPoint p₀ q₀ (quaternionicCutoffParameterConstants p₀ q₀ p₁ q₁)

variable {p q : ℕ}

def quaternionicCutoffParameterFullLeft (e : Fin p ≃ Fin p₀ ⊕ Fin p₁) :
    Matrix.symplecticGroup (Fin p) B :=
  symplecticCutoffAssembly e (quaternionicCutoffParameterRetainedLeft p₀ q₀ p₁ q₁)
    (quaternionicCutoffParameterLeft p₀ q₀ p₁ q₁)

def quaternionicCutoffParameterFullRight (e : Fin q ≃ Fin q₀ ⊕ Fin q₁) :
    Matrix.symplecticGroup (Fin q) B :=
  symplecticCutoffAssembly e (quaternionicCutoffParameterRetainedRight p₀ q₀ p₁ q₁)
    (quaternionicCutoffParameterRight p₀ q₀ p₁ q₁)

/-- Evaluation of the original compact product at all retained
symplectic and exterior general-linear parameters. -/
def quaternionicCutoffParameterAmbientEval
    (e : Fin p ≃ Fin p₀ ⊕ Fin p₁) (d : Fin q ≃ Fin q₀ ⊕ Fin q₁) :
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] B :=
  quaternionicCompactProductComplexEval p q
    (quaternionicCutoffParameterFullLeft p₀ q₀ p₁ q₁ e)
    (quaternionicCutoffParameterFullRight p₀ q₀ p₁ q₁ d)

variable {S : Type} [CommRing S] [Algebra ℂ S]
  (f : quaternionicCutoffParameterBase p₀ q₀ →ₐ[ℂ] S)
  (g : Matrix.GeneralLinearGroup (Fin p₁) S) (h : Matrix.GeneralLinearGroup (Fin q₁) S)

theorem quaternionicCutoffParameterRetainedLeft_eval :
    (quaternionicCutoffParameterRetainedLeft p₀ q₀ p₁ q₁).val.map
      (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h) =
      (quaternionicCompactLeftPoint p₀ q₀ f).val := by
  change (quaternionicCompactLeftPoint p₀ q₀ _).val.map _ = _
  rw [← quaternionicCompactLeftPoint_map, quaternionicCutoffParameterEval_constants]

theorem quaternionicCutoffParameterRetainedRight_eval :
    (quaternionicCutoffParameterRetainedRight p₀ q₀ p₁ q₁).val.map
      (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h) =
      (quaternionicCompactRightPoint p₀ q₀ f).val := by
  change (quaternionicCompactRightPoint p₀ q₀ _).val.map _ = _
  rw [← quaternionicCompactRightPoint_map, quaternionicCutoffParameterEval_constants]

theorem quaternionicCutoffParameterFullLeft_eval (e : Fin p ≃ Fin p₀ ⊕ Fin p₁) :
    (quaternionicCutoffParameterFullLeft p₀ q₀ p₁ q₁ e).val.map
      (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h) =
      (symplecticCutoffAssembly e (quaternionicCompactLeftPoint p₀ q₀ f) g).val := by
  apply symplecticCutoffAssembly_map
  · exact quaternionicCutoffParameterRetainedLeft_eval p₀ q₀ p₁ q₁ f g h
  · apply Units.ext
    exact quaternionicCutoffParameterEval_left p₀ q₀ p₁ q₁ f g h

theorem quaternionicCutoffParameterFullRight_eval (d : Fin q ≃ Fin q₀ ⊕ Fin q₁) :
    (quaternionicCutoffParameterFullRight p₀ q₀ p₁ q₁ d).val.map
      (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h) =
      (symplecticCutoffAssembly d (quaternionicCompactRightPoint p₀ q₀ f) h).val := by
  apply symplecticCutoffAssembly_map
  · exact quaternionicCutoffParameterRetainedRight_eval p₀ q₀ p₁ q₁ f g h
  · apply Units.ext
    exact quaternionicCutoffParameterEval_right p₀ q₀ p₁ q₁ f g h

/-- Specialization of the full parameter family gives the prescribed
original compact-product point, with both symplectic and general-linear
factors retained. -/
theorem quaternionicCutoffParameterAmbientEval_specialize
    (e : Fin p ≃ Fin p₀ ⊕ Fin p₁) (d : Fin q ≃ Fin q₀ ⊕ Fin q₁) :
    (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h).comp
      (quaternionicCutoffParameterAmbientEval p₀ q₀ p₁ q₁ e d) =
      quaternionicCompactProductComplexEval p q
        (symplecticCutoffAssembly e (quaternionicCompactLeftPoint p₀ q₀ f) g)
        (symplecticCutoffAssembly d (quaternionicCompactRightPoint p₀ q₀ f) h) := by
  apply quaternionicCompactProductCoordinate_ext p q
  apply (quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S).injective
  rw [quaternionicCompactProductMatrix_factor_points, quaternionicCompactProductComplexEval_blocks]
  congr 1
  · rw [quaternionicCompactLeftPoint_map]
    unfold quaternionicCutoffParameterAmbientEval
    rw [quaternionicCompactLeftPoint_eval]
    exact quaternionicCutoffParameterFullLeft_eval p₀ q₀ p₁ q₁ f g h e
  · rw [quaternionicCompactRightPoint_map]
    unfold quaternionicCutoffParameterAmbientEval
    rw [quaternionicCompactRightPoint_eval]
    exact quaternionicCutoffParameterFullRight_eval p₀ q₀ p₁ q₁ f g h d

end ClassicalFPP.SectionFive
