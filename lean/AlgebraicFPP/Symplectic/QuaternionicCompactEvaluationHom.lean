import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation
import ClassicalFPP.SectionFiveQuaternionicComplexPointEquiv
import ClassicalFPP.ProductPointEquivalence

/-! Evaluation on pairs of complex symplectic matrices preserves multiplication. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive

open WithConv
variable (p q : ℕ)
local notation "L[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "G" => (Matrix.symplecticGroup (Fin p) ℂ × Matrix.symplecticGroup (Fin q) ℂ)
local notation "E" => productPointEquiv L[p] L[q]

def compactPairEvaluation : G →* WithConv ((A) →ₐ[ℂ] ℂ) :=
  let f : Matrix.symplecticGroup (Fin p) ℂ →* WithConv ((ℂ ⊗[ℝ] L[p]) →ₐ[ℂ] ℂ) :=
    (quaternionicCompactSymplecticPointEquiv p).symm.toMonoidHom
  let g : Matrix.symplecticGroup (Fin q) ℂ →* WithConv ((ℂ ⊗[ℝ] L[q]) →ₐ[ℂ] ℂ) :=
    (quaternionicCompactSymplecticPointEquiv q).symm.toMonoidHom
  (E).symm.toMonoidHom.comp (f.prodMap g)

theorem compactPairEvaluation_apply (g : G) :
    compactPairEvaluation p q g =
      toConv (quaternionicCompactProductComplexEval p q g.1 g.2) := by
  apply (E).injective
  change (E) ((E).symm ((quaternionicCompactSymplecticPointEquiv p).symm g.1,
    (quaternionicCompactSymplecticPointEquiv q).symm g.2)) = _
  rw [MulEquiv.apply_symm_apply,quaternionicCompactSymplecticPointEquiv_symm,
    quaternionicCompactSymplecticPointEquiv_symm]
  exact Prod.ext
    (WithConv.ext (quaternionicCompactProductComplexEval_left p q g.1 g.2).symm)
    (WithConv.ext (quaternionicCompactProductComplexEval_right p q g.1 g.2).symm)

end ClassicalFPP.SectionFive
