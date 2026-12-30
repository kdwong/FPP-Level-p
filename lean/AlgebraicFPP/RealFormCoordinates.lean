import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalTypeARealForms
import AlgebraicFPP.ClassicalStarRealForm
import AlgebraicFPP.ClassicalMatrixRealForms
import AlgebraicFPP.RealLinearEquations
import AlgebraicFPP.RealOrthogonalEquations

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

open SectionSix SectionNine

variable {g A : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing A] [HopfAlgebra ℝ A]
local notation "σ" => complexificationConjugation g

/-- The real classification gives the required matrix descriptions
relative to the Cartan involution of an arbitrary compact pair. -/
theorem RealMatrixForm.coordinates (h : RealMatrixForm g)
    (P : CartanPair A g) : MatrixAlternatives P := by
  cases h with
  | compact hc =>
      obtain ⟨e,he⟩ := CartanPair.exists_intertwining_equiv
        LieEquiv.refl P.theta LieEquiv.refl P.isCartan hc
      exact .compact (LieEquiv.ext fun x ↦ e.injective (he x))
  | symplectic e => exact .symplectic e
  | symplecticSignature hn e => exact .symplecticSignature hn e
  | orthogonal ord hδ e => exact .orthogonal ord hδ e
  | orthogonalStar f hf =>
      obtain ⟨φ,hr⟩ := complex_orthogonal_of_real_skew f hf
      obtain ⟨M⟩ := adapted_star P φ hr
      exact .orthogonalStar M
  | @unitarySignature p q _ f hf =>
      obtain ⟨M,hr⟩ := complex_linear_of_signature f hf
      let D := unitarySignatureMatrix p q
      have hc (X) : M.φ (σ X) = -(D * M.φ X * D)ᴴ := by
        dsimp only [D]
        rw [hr,conjTranspose_mul,conjTranspose_mul,signature_selfAdjoint,Matrix.mul_assoc]
      obtain ⟨N,ht,hN⟩ := adapted_typeA P M (fun Z ↦ D * Z * D) (signature_star p q) hc
      refine .unitarySignature N ht (fun X ↦ ?_)
      dsimp only [D] at hN
      rw [hN,conjTranspose_mul,conjTranspose_mul,signature_selfAdjoint,Matrix.mul_assoc]
  | @realLinear m odd hn f hf =>
      obtain ⟨M,hr⟩ := complex_linear_of_real f hf
      let r := TypeBD.opposite (n := m+1) (odd := odd)
      let e := fun _ : Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1) ↦ (1 : ℂ)
      have hc (X) : M.φ (σ X) = -(pairedTranspose r e (M.φ X))ᴴ := by
        ext i j
        simp only [hr,Matrix.neg_apply,conjTranspose_apply,pairedTranspose,e,r,one_mul,
          star_neg,neg_neg]
      obtain ⟨N,ht,hN⟩ := adapted_typeA P M _ (pairedTranspose_star r e (fun _ ↦ star_one _)) hc
      refine .realLinear hn N ?_ ?_
      · intro X i j
        rw [ht]
        simp only [pairedTranspose,e,r,one_mul]
      · intro X hX
        rw [hN,← ht,hX]
  | @quaternionicLinear n _ f hf =>
      obtain ⟨M,hr⟩ := complex_linear_of_quaternionic f hf
      let r := SectionEight.opposite (n := n)
      let e := TypeC.sign (n := n)
      have he (i) : star (e i) = e i := by
        cases i <;> simp [e,TypeC.sign]
      have hc (X) : M.φ (σ X) = -(pairedTranspose r e (M.φ X))ᴴ := by
        ext i j
        rw [hr]
        change e i * e j * star (M.φ X (r i) (r j)) = -star (-(e j * e i * M.φ X (r i) (r j)))
        simp only [star_neg,neg_neg,star_mul,he]
        ring
      obtain ⟨N,ht,hN⟩ := adapted_typeA P M _ (pairedTranspose_star r e he) hc
      refine .quaternionicLinear N ?_ ?_
      · intro X i j
        rw [ht]
        rfl
      · intro X hX
        rw [hN,← ht,hX]

/-- The classification of real Lie algebras suffices in the reduction
on page 68, independently of any choices in the representation. -/
theorem ClassicalLieClassification.cartan (hc : ClassicalLieClassification) :
    RealFormClassification := by
  intro g _ _ _ _ _ A _ _ P hs l _ _ _ _ ht e
  exact (hc hs l ht e).coordinates P

end Complexification
end ClassicalFPP.ABPTV
