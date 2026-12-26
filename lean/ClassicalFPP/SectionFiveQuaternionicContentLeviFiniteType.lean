import ClassicalFPP.SectionFiveQuaternionicContentCompactLeviAlgebra
import ClassicalFPP.SectionFiveQuaternionicCompactEquivalence
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.ProductCoordinateTensor
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Finite type and point separation for the quaternionic compact content centralizer. -/

noncomputable section

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 500000

open ClassicalFPP.RationalComodule Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}

theorem quaternionicCompactProductCoordinate_finiteType :
    Algebra.FiniteType ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) := by
  have h₁ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra p) :=
    Algebra.FiniteType.equiv
      (inferInstance : Algebra.FiniteType ℂ (symplecticCoordinateAlgebra ℂ p))
      (quaternionicCompactSymplecticHopfEquiv p).toAlgEquiv
  have h₂ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra q) :=
    Algebra.FiniteType.equiv
      (inferInstance : Algebra.FiniteType ℂ (symplecticCoordinateAlgebra ℂ q))
      (quaternionicCompactSymplecticHopfEquiv q).toAlgEquiv
  letI := h₁
  letI := h₂
  have hT : Algebra.FiniteType ℂ
      ((ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra p) ⊗[ℂ]
        (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra q)) :=
    Algebra.FiniteType.trans h₁ inferInstance
  exact Algebra.FiniteType.equiv hT
    (productCoordinateTensorEquiv
      (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q))

theorem quaternionicContentCompactLevi_finiteType
    (α : Weight p) (β : Weight q) :
    Algebra.FiniteType ℂ (quaternionicContentCompactLeviCoordinateAlgebra α β) := by
  letI : Algebra.FiniteType ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) :=
    quaternionicCompactProductCoordinate_finiteType
  exact Algebra.FiniteType.of_surjective
    (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom
    (quaternionicContentCompactLeviRestriction_surjective α β)

/-- If the compact content-centralizer quotient is reduced, its complex
algebraic points separate its coordinate functions. -/
theorem quaternionicContentCompactLevi_points_of_reduced
    (α : Weight p) (β : Weight q)
    [IsReduced (quaternionicContentCompactLeviCoordinateAlgebra α β)] :
    AlgebraicPointsSeparate (quaternionicContentCompactLeviCoordinateAlgebra α β) := by
  letI := quaternionicContentCompactLevi_finiteType α β
  exact algebraicPointsSeparate_of_reduced_finiteType _

/-- For this finite type quotient over the complex numbers, algebraic point
separation is equivalent to reducedness. -/
theorem quaternionicContentCompactLevi_points_iff_reduced
    (α : Weight p) (β : Weight q) :
    AlgebraicPointsSeparate (quaternionicContentCompactLeviCoordinateAlgebra α β) ↔
      IsReduced (quaternionicContentCompactLeviCoordinateAlgebra α β) := by
  constructor
  · intro h
    constructor
    intro x hx
    apply h x 0
    intro f
    obtain ⟨n, hn⟩ := hx
    have hn' : (f x) ^ n = 0 := by simpa only [map_pow, map_zero] using congrArg f hn
    simpa only [map_zero] using (IsReduced.eq_zero (f x) ⟨n, hn'⟩)
  · intro h
    letI := h
    exact quaternionicContentCompactLevi_points_of_reduced α β

/-- Point separation for the actual compact content centralizer is equivalent
to radicality of its explicit matrix-commutator ideal. -/
theorem quaternionicContentCompactLevi_points_iff_matrixIdeal_radical
    (α : Weight p) (β : Weight q) :
    AlgebraicPointsSeparate (quaternionicContentCompactLeviCoordinateAlgebra α β) ↔
      (matrixCentralizerIdeal (quaternionicCompactProductMatrix p q)
        (quaternionicContentMatrix α β)).IsRadical := by
  rw [quaternionicContentCompactLevi_points_iff_reduced,
    ← quaternionicContentCentralizerHopfIdeal_toIdeal α β]
  exact (Ideal.isRadical_iff_quotient_reduced _).symm

end ClassicalFPP.SectionFive
