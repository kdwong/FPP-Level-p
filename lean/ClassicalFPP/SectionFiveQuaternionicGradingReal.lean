import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! The original content grading is the imaginary multiple of a compact real element. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem imaginary_compact_of_involutions {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (z : ℂ ⊗[ℝ] L)
    (hθ : complexificationLieEquiv θ z = z) (hconj : complexificationConjugation L z = -z) :
    ∃ X : fixedLieSubalgebra θ, z = Complex.I ⊗ₜ[ℝ] (X : L) := by
  have hr (w : ℂ ⊗[ℝ] L) :
      complexificationPart Complex.reLm (complexificationConjugation L w) =
        complexificationPart Complex.reLm w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c x => simp [complexificationConjugation_tmul, complexificationPart_tmul]
  have he : complexificationPart Complex.reLm z = -complexificationPart Complex.reLm z := by
    simpa only [hr, map_neg] using congrArg (complexificationPart Complex.reLm) hconj
  have hz : complexificationPart Complex.reLm z = 0 := by
    have hzero : (2 : ℝ) • complexificationPart Complex.reLm z = 0 := by
      rw [two_smul]
      exact (congrArg (complexificationPart Complex.reLm z + ·) he).trans (add_neg_cancel _)
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hi := complexificationPart_baseChange Complex.imLm θ.toLinearMap z
  change complexificationPart Complex.imLm (complexificationLieEquiv θ z) =
    θ (complexificationPart Complex.imLm z) at hi
  have hx : θ (complexificationPart Complex.imLm z) = complexificationPart Complex.imLm z :=
    hi.symm.trans (congrArg (complexificationPart Complex.imLm) hθ)
  refine ⟨⟨_, (mem_fixedLieSubalgebra θ _).mpr hx⟩, ?_⟩
  simpa only [hz, TensorProduct.tmul_zero, zero_add] using complexification_eq_parts z

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε

theorem quaternionicDiagonalGrading_conjugation (a : I → ℝ) :
    complexificationConjugation g₀ (quaternionicDiagonalGrading ε hε a) =
      -quaternionicDiagonalGrading ε hε a := by
  let z := quaternionicDiagonalGrading ε hε a
  let H := (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)
  have hs : star ((E) z).val = ((E) z).val := by
    rw [quaternionicDiagonalGrading_matrix]
    change star (symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val =
      (symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val
    rw [symplecticLevi_diagonal_matrix]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [Matrix.star_apply, nativeSignedDiagonal, hij, eq_comm]
  have ht := quaternionicSymplecticComplexification_theta ε hε z
  rw [quaternionicDiagonalGrading_theta] at ht
  apply (E).injective
  change (E) (complexificationConjugation g₀ z) = (E) (-z)
  rw [map_neg]
  apply Subtype.ext
  change ((E) (complexificationConjugation g₀ z)).val = -((E) z).val
  calc
    _ = -H * star ((E) z).val * H := quaternionicSymplecticComplexification_conjugation ε hε z
    _ = -(H * ((E) z).val * H) := by rw [hs]; simp only [Matrix.neg_mul]
    _ = _ := congrArg Neg.neg ht.symm

theorem quaternionicDiagonalGrading_imaginary_compact (a : I → ℝ) :
    ∃ X : fixedLieSubalgebra (quaternionicSymplecticCartan ε hε),
      quaternionicDiagonalGrading ε hε a = Complex.I ⊗ₜ[ℝ] (X : g₀) :=
  imaginary_compact_of_involutions _ _ (quaternionicDiagonalGrading_theta ε hε a)
    (quaternionicDiagonalGrading_conjugation ε hε a)

theorem quaternionicContentGrading_imaginary_compact {p q : ℕ} (α : Weight p) (β : Weight q) :
    ∃ X : fixedLieSubalgebra (quaternionicSymplecticCartan (signaturePlaneSign (Fin p) (Fin q))
        (signaturePlaneSign_square (Fin p) (Fin q))),
      quaternionicContentGrading α β = Complex.I ⊗ₜ[ℝ]
        (X : quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicDiagonalGrading_imaginary_compact _ _ _

end ClassicalFPP.SectionFive
