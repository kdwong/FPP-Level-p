import AlgebraicFPP.CompactGramDual
import ClassicalFPP.HermitianRestriction

/-! The positive real weight form induced by the Killing form. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
open scoped ComplexConjugate
open LieModule
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (h : LieSubalgebra ℂ P.k)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (𝔤)
local notation "σ" => complexificationConjugation g
local notation "W" => Module.Dual ℂ h

variable (hr : ∀ x : h, ∃ y : h, y.val.val = complexificationConjugation g x.val.val)

local notation "d" => representative h hr

/-- The norm on compact weights obtained by duality from the intrinsic
Cartan form. -/
def metric : LinearMap.BilinForm ℝ (W) :=
  let i := (P.k.incl.toLinearMap.comp h.incl.toLinearMap).comp (d).toLinearMap
  hermitianRealPart ((P.cartanHermitianForm.compl₂ i).comp i)

theorem metric_apply (μ ν : W) :
    metric h hr μ ν = (P.cartanHermitianForm ((d) μ).val.val ((d) ν).val.val).re := rfl

theorem metric_eq (μ ν : W) :
    metric h hr μ ν =
      -(κ ((d) ν).val.val (σ ((d) μ).val.val)).re := by
  rw [metric_apply,P.cartanHermitianForm_compact,
    show κ (σ ((d) μ).val.val) ((d) ν).val.val =
      κ ((d) ν).val.val (σ ((d) μ).val.val) from traceForm_comm ℂ (𝔤) (𝔤) _ _,
    Complex.neg_re]

theorem metric_symmetric : (metric h hr).IsSymm := by
  constructor
  intro μ ν
  rw [metric_apply,metric_apply]
  have he : conj (P.cartanHermitianForm ((d) μ).val.val ((d) ν).val.val) =
      P.cartanHermitianForm ((d) ν).val.val ((d) μ).val.val :=
    P.cartanHermitianForm_symm.eq _ _
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re he)

theorem metric_positive (μ : W) (hμ : μ ≠ 0) : 0 < metric h hr μ μ := by
  rw [metric_apply]
  apply P.cartanHermitianForm_positive
  intro hx
  have he : (d) μ = 0 := Subtype.ext (Subtype.ext hx)
  exact hμ ((d).injective (he.trans (map_zero _).symm))

/-- Orthogonality of every complex multiple of the dual coroot
to the weights vanishing on that coroot. -/
theorem metric_orthogonal (c : h) (hc : σ c.val.val = -c.val.val)
    (μ : W) (hμ : μ c = 0) (z : ℂ) : metric h hr (z • gram h c) μ = 0 := by
  rw [metric_eq,map_smul,representative_gram]
  change -(κ ((d) μ).val.val (σ (z • c.val.val))).re = 0
  rw [complexificationConjugation_smul,hc,map_smul,map_neg,
    ← representative_eq,hμ,neg_zero,smul_zero,Complex.zero_re,neg_zero]

end ClassicalFPP.CompactFactor
