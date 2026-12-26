import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourCorestrictFiniteMultiplicities
import ClassicalFPP.SectionFourEnvelopingFiniteTransport

/-! Harish--Chandra modules under simultaneous coordinate and Lie equivalences. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
universe u
variable {A B g h : Type u}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- Simultaneous coordinate and Lie equivalences preserve finite
generation and all rational compact multiplicities of the same module. -/
theorem pairCoordinateTransport_harishChandra
    (P : PairCoordinates (ℂ ⊗[ℝ] A) g) (Q : PairCoordinates (ℂ ⊗[ℝ] B) h)
    (φ : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)) (j : h ≃ₗ⁅ℂ⁆ g)
    (hinc : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (x : h),
      j (atPoint k Q.adjoint x) = atPoint (k.comp φ.toBialgHom.toAlgHom) P.adjoint (j x))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (Y : GKModule.{u} P) (hY : Y.IsHarishChandra) :
    (pairCoordinateTransport P Q φ.toBialgHom j.toLieHom hinc hadj hB Y).IsHarishChandra := by
  rw [GKModule.isHarishChandra_iff] at hY ⊢
  constructor
  · exact finite_enveloping_comp_lieEquiv j Y.action hY.1
  · exact corestrict_finiteMultiplicities_of_bialgEquiv φ Y.coaction hY.2

/-- Inverse transport across the same coordinate isomorphism preserves
the Harish-Chandra property and irreducibility. -/
theorem pairCoordinateEquivalenceOfIso_inverse_admissibility
    (P : PairCoordinates (ℂ ⊗[ℝ] A) g) (Q : PairCoordinates (ℂ ⊗[ℝ] B) h)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (φ : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)) (j : h ≃ₗ⁅ℂ⁆ g)
    (hinc : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (x : h),
      j (atPoint k Q.adjoint x) = atPoint (k.comp φ.toBialgHom.toAlgHom) P.adjoint (j x))
    (Y : GKModule.{u} Q) (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    let W := (pairCoordinateEquivalenceOfIso P Q hB φ j hinc hadj).inverse.obj Y
    W.IsHarishChandra ∧ W.IsIrreducible := by
  intro W
  rw [GKModule.isHarishChandra_iff] at hY ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact finite_enveloping_comp_lieEquiv j.symm Y.action hY.1
  · exact corestrict_finiteMultiplicities_of_bialgEquiv φ.symm Y.coaction hY.2
  · letI := Y.coaction
    letI := W.coaction
    let e := corestrictSubcomoduleOrderIso φ.symm.toBialgHom.toCoalgHom φ.symm.injective Y.coaction
    refine ⟨hI.1, ?_⟩
    intro S hS
    let U := e.symm S
    have hU : ∀ x v, v ∈ U → Y.action x v ∈ U := by
      intro x v hv
      obtain ⟨y, rfl⟩ := j.symm.surjective x
      exact hS y v hv
    rcases hI.2 U hU with hs | hs
    · exact Or.inl ((e.apply_symm_apply S).symm.trans ((congrArg e hs).trans e.map_bot))
    · exact Or.inr ((e.apply_symm_apply S).symm.trans ((congrArg e hs).trans e.map_top))

end ClassicalFPP.SectionFour
