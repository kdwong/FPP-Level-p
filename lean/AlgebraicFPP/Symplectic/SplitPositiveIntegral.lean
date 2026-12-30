import AlgebraicFPP.Symplectic.CompactRealIntegral
import AlgebraicFPP.Symplectic.CompactQuotientDensity
import ClassicalFPP.SectionFourLemma47CompactCoordinate
import ClassicalFPP.SectionFourOriginalCompactAlgebraicSemisimple

/-! A normalized positive integral on the compact subgroup of a split Levi. -/
noncomputable section

open Matrix Representation WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open TauCeti.GeneralLinear Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct InnerProductSpace ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (d : Fin n → ℝ)
local notation "K₀" => lemma47SplitCompactCoordinate d
local notation "A" => ℂ ⊗[ℝ] K₀
local notation "Kᵣ" => WithConv (K₀ →ₐ[ℝ] ℝ)
local notation "ε" => complexPointHom K₀
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ A A)
local notation "ρ" => ((pointRepresentation reg).comp ε)

/-- The conclusion holds for all block sizes of the split Levi. -/
theorem splitLevi_real_points_separate :
    SeparatingPointFamily (fun k : Kᵣ ↦ (ε k).ofConv) :=
  fun a b h ↦ (splitCompactRealization n).real_quotient_separating
    (lemma47SplitCompactRestriction d).hom (lemma47SplitCompactComplexRestriction_surjective d)
    a b (fun p ↦ h (toConv p))

/-- Restriction of regular functions agrees with the inclusion of the
real points of the stabilizer into the ambient compact group. -/
theorem splitLevi_real_point_lift (k : Kᵣ) :
    ∃ u : WithConv (compactSymplecticCoordinateAlgebra n →ₐ[ℝ] ℝ),
      (ε k).ofConv.comp (lemma47SplitCompactComplexRestriction d).toAlgHom =
        (complexPointHom _ u).ofConv :=
  ABPTV.CompactRealization.restrict_complex_point (lemma47SplitCompactRestriction d).hom k

/-- A real algebraic compact point respects the real-form conjugation
on the complex coordinate algebra. -/
theorem splitLevi_real_point_conjugate (k : Kᵣ) (a : A) :
    (ε k).ofConv ((CoordinateConjugation.complexification K₀).equiv a) =
      conj ((ε k).ofConv a) := by
  have h := congrArg (fun p : WithConv (A →ₐ[ℂ] ℂ) ↦ p.ofConv a)
    (complexificationConjugation_fixed_realPoint k.ofConv)
  change conj ((ε k).ofConv ((CoordinateConjugation.complexification K₀).equiv a)) =
    (ε k).ofConv a at h
  exact (Complex.conj_conj _).symm.trans (congrArg conj h)

/-- The regular coordinate algebra has a normalized invariant
functional positive on the square of every nonzero coefficient. -/
theorem exists_splitLevi_positive_integral :
    let γ := CoordinateConjugation.complexification K₀
    ∃ Λ : A →ₗ[ℂ] ℂ, Λ 1 = 1 ∧ (∀ k a, Λ (ρ k a) = Λ a) ∧
      (∀ a, Λ (γ.equiv a) = conj (Λ a)) ∧
      (∀ a, a ≠ 0 → 0 < (Λ (γ.equiv a * a)).re) :=
  (splitCompactRealization n).closed_regular_integral (lemma47SplitCompactRestriction d).hom
    (lemma47SplitCompactComplexRestriction_surjective d) (splitLevi_real_points_separate d)

end ClassicalFPP.SectionFour
