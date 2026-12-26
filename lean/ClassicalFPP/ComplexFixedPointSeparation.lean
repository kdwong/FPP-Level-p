import ClassicalFPP.ComplexPointHom
import ClassicalFPP.RealPointHermitianAlgebraic

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP

variable (A₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀]

/-- Separation by real points implies separation by the fixed points of
complex conjugation, without a topological hypothesis. -/
theorem complexFixedPointSubgroup_separating
    (hreal : ∀ a b : A₀,
      (∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) → a = b) :
    RationalComodule.SeparatingPointFamily
      (fun k : (CoordinateConjugation.complexification A₀).fixedPointSubgroup ↦
        (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)).ofConv) := by
  have hcomplex := (RationalComodule.complexPointFamily_separating_iff
    (fun p : A₀ →ₐ[ℝ] ℝ ↦ p)).mpr hreal
  intro x y hxy
  apply hcomplex x y
  intro p
  let k : (CoordinateConjugation.complexification A₀).fixedPointSubgroup :=
    ⟨RationalComodule.complexPointHom A₀ (toConv p),
      complexificationConjugation_fixed_realPoint p⟩
  exact hxy k

end ClassicalFPP
