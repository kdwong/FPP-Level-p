import ClassicalFPP.SectionFiveQuaternionicRealPointSeparation
import ClassicalFPP.SectionFiveQuaternionicCompactTangentConjugation
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.SectionFiveCompactSymplecticRealForm
import ClassicalFPP.RationalHermitianDifferential

/-! Positive Hermitian forms and the actual symplectic adjoint operation. -/

noncomputable section
open LieAlgebra Matrix WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "A₀" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] A₀
local notation "g" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "E" => quaternionicCompactDefiningLieEquiv r
local notation "γ" => CoordinateConjugation.complexification A₀

private theorem equiv_symm_conjugation {S T : Type*} (e : S ≃ T)
    (f : S → S) (j : T → T) (he : ∀ x, e (f x) = j (e x)) (y : T) :
    f (e.symm y) = e.symm (j y) :=
  e.injective (((he (e.symm y)).trans (congrArg j (e.apply_symm_apply y))).trans
    (e.apply_symm_apply (j y)).symm)

private theorem tangent_conjugation_symm (X : g) :
    (γ).tangent ((E).symm X) = (E).symm (-compactSymplecticAdjoint X) := by
  exact equiv_symm_conjugation (E).toLinearEquiv.toEquiv (γ).tangent
    (fun Y ↦ -compactSymplecticAdjoint Y)
    (fun D ↦ Subtype.ext (quaternionicCompactDefiningLieEquiv_conjugation r D)) X

/-- Every finite-dimensional original rational compact representation
has a positive Hermitian form for which the adjoint of the action of a
symplectic matrix is the action of its conjugate transpose. -/
theorem quaternionicCompact_exists_positive_adjoint_form
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ B V) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ X : g, ∀ v w,
        p (quaternionicCompactMatrixAction r c X v) w =
          p v (quaternionicCompactMatrixAction r c (compactSymplecticAdjoint X) w)) ∧
      ∀ v, v ≠ 0 → 0 < (p v v).re := by
  obtain ⟨p, hs, hi, hp⟩ := quaternionicCompact_exists_positive_algebraic_form r c
  have hskew (X : g) (v w : V) :
      p (quaternionicCompactMatrixAction r c (-compactSymplecticAdjoint X) v) w +
        p v (quaternionicCompactMatrixAction r c X w) = 0 := by
    have h := sesquilinear_differential_of_invariant (γ)
      (quaternionicCompactAlgebraicPointsSeparate r) c p hi ((E).symm X) v w
    have he := congrArg
      (fun Z : AlgebraicGroupLieAlgebra ℂ B ↦
        p (LinearMap.tensorComponent (tangentFunctional B Z) (c.coact v)) w +
          p v (quaternionicCompactMatrixAction r c X w))
      (tangent_conjugation_symm r X)
    exact he.symm.trans h
  refine ⟨p, hs, ?_, hp⟩
  intro X v w
  have hXX : compactSymplecticAdjoint (compactSymplecticAdjoint X) = X :=
    Subtype.ext (Matrix.conjTranspose_conjTranspose X.val)
  have h : -p (quaternionicCompactMatrixAction r c X v) w +
      p v (quaternionicCompactMatrixAction r c (compactSymplecticAdjoint X) w) = 0 := by
    simpa only [hXX, map_neg, LinearMap.neg_apply] using
      hskew (compactSymplecticAdjoint X) v w
  have he : p v (quaternionicCompactMatrixAction r c (compactSymplecticAdjoint X) w) -
      p (quaternionicCompactMatrixAction r c X v) w = 0 := by
    simpa only [sub_eq_add_neg, add_comm] using h
  exact (sub_eq_zero.mp he).symm

end ClassicalFPP.SectionFive
