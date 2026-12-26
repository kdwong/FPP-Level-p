import ClassicalFPP.GeneralLinearParameterAlgebra
import ClassicalFPP.SectionFiveQuaternionicProductConnected
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.FiniteCoefficientHopf

/-! Integral parameters for the symplectic and general-linear cutoff factors. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The original compact product coordinate algebra is integral after
complexification, by its already established point separation and
connectedness. -/
theorem quaternionicCompactProductCoordinate_isDomain (p q : ℕ) :
    IsDomain (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) :=
  isDomain_of_connected_algebraicPointsSeparate
    (B := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
    (quaternionicCompactProductAlgebraicPointsSeparate p q)
    (quaternionicCompactProductCoordinate_connected p q)

variable (p₀ q₀ p₁ q₁ : ℕ)

def quaternionicCutoffParameterBase : CommAlgCat ℂ :=
  CommAlgCat.of ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p₀ q₀)

abbrev quaternionicCutoffLeftParameterAlgebra :=
  generalLinearParameterAlgebra (quaternionicCutoffParameterBase p₀ q₀) p₁

/-- The two retained symplectic factors and the independent exterior
general-linear factors. No positive-rank hypothesis is imposed. -/
abbrev quaternionicCutoffParameterAlgebra :=
  generalLinearParameterAlgebra (quaternionicCutoffLeftParameterAlgebra p₀ q₀ p₁) q₁

theorem quaternionicCutoffParameterAlgebra_isDomain :
    IsDomain (quaternionicCutoffParameterAlgebra p₀ q₀ p₁ q₁) := by
  letI : IsDomain (quaternionicCutoffParameterBase p₀ q₀) :=
    quaternionicCompactProductCoordinate_isDomain p₀ q₀
  letI := generalLinearParameterAlgebra_isDomain (quaternionicCutoffParameterBase p₀ q₀) p₁
  exact generalLinearParameterAlgebra_isDomain
    (quaternionicCutoffLeftParameterAlgebra p₀ q₀ p₁) q₁

def quaternionicCutoffParameterConstants :
    quaternionicCutoffParameterBase p₀ q₀ →ₐ[ℂ] quaternionicCutoffParameterAlgebra p₀ q₀ p₁ q₁ :=
  (generalLinearParameterConstants (quaternionicCutoffLeftParameterAlgebra p₀ q₀ p₁) q₁).comp
    (generalLinearParameterConstants (quaternionicCutoffParameterBase p₀ q₀) p₁)

def quaternionicCutoffParameterLeft : Matrix.GeneralLinearGroup (Fin p₁)
    (quaternionicCutoffParameterAlgebra p₀ q₀ p₁ q₁) :=
  Matrix.GeneralLinearGroup.map
    (generalLinearParameterConstants (quaternionicCutoffLeftParameterAlgebra p₀ q₀ p₁) q₁).toRingHom
    (generalLinearParameterMatrix (quaternionicCutoffParameterBase p₀ q₀) p₁)

def quaternionicCutoffParameterRight : Matrix.GeneralLinearGroup (Fin q₁)
    (quaternionicCutoffParameterAlgebra p₀ q₀ p₁ q₁) :=
  generalLinearParameterMatrix (quaternionicCutoffLeftParameterAlgebra p₀ q₀ p₁) q₁

variable {S : Type} [CommRing S] [Algebra ℂ S]
  (f : quaternionicCutoffParameterBase p₀ q₀ →ₐ[ℂ] S)
  (g : Matrix.GeneralLinearGroup (Fin p₁) S) (h : Matrix.GeneralLinearGroup (Fin q₁) S)

/-- Specialization at arbitrary retained symplectic data and exterior
general-linear matrices. -/
def quaternionicCutoffParameterEval : quaternionicCutoffParameterAlgebra p₀ q₀ p₁ q₁ →ₐ[ℂ] S :=
  generalLinearParameterEval (quaternionicCutoffLeftParameterAlgebra p₀ q₀ p₁) q₁
    (generalLinearParameterEval (quaternionicCutoffParameterBase p₀ q₀) p₁ f g) h

theorem quaternionicCutoffParameterEval_constants :
    (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h).comp
      (quaternionicCutoffParameterConstants p₀ q₀ p₁ q₁) = f := by
  unfold quaternionicCutoffParameterEval quaternionicCutoffParameterConstants
  rw [← AlgHom.comp_assoc, generalLinearParameterEval_constants,
    generalLinearParameterEval_constants]

theorem quaternionicCutoffParameterEval_left :
    (quaternionicCutoffParameterLeft p₀ q₀ p₁ q₁).val.map
      (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h) = g.val := by
  change ((generalLinearParameterMatrix (quaternionicCutoffParameterBase p₀ q₀) p₁).val.map
    (generalLinearParameterConstants (quaternionicCutoffLeftParameterAlgebra p₀ q₀ p₁) q₁)).map
      (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h) = _
  rw [Matrix.map_map, ← AlgHom.coe_comp]
  unfold quaternionicCutoffParameterEval
  rw [generalLinearParameterEval_constants, generalLinearParameterEval_matrix]

theorem quaternionicCutoffParameterEval_right :
    (quaternionicCutoffParameterRight p₀ q₀ p₁ q₁).val.map
      (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h) = h.val :=
  generalLinearParameterEval_matrix _ _ _ _

end ClassicalFPP.SectionFive
