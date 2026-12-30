import AlgebraicFPP.StabilizerChange
import AlgebraicFPP.HCRealization
import ClassicalFPP.SectionTenRealDescent
import ClassicalFPP.ParabolicCoordinateConjugation

/-! A real compact Levi for an arbitrary weakly good realization. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option autoImplicit false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {P : CartanPair A g}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))

/-- When the adjoint representation is defined over the reals, a weakly
good realization admits a real presentation of the compact Levi. The
original Levi parameter is unchanged by the change of coordinates. -/
theorem HasProperWeaklyGood.real_form (hP : P.AdjointDefinedOverReal)
    (X : HC.{0} (ambient P ha)) [hX : Simple X] (h : HasProperWeaklyGood ha X) :
    ∃ (D : Type) (d : CommRing D) (_ : @HopfAlgebra ℝ D _ d.toSemiring)
      (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] D))
      (hd : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] D)), WeaklyGoodAt ha X Q hd := by
  obtain ⟨I,hI,hHopf,Q,hi,hQ⟩ := h
  letI := finiteType_levi Q
  obtain ⟨D,d,hD,⟨e⟩⟩ := (Q.compactLeviCoordinateConjugation hP).exists_real_form
  let r := e.symm.toBialgHom.comp Q.restriction
  have hs : Function.Surjective r := e.symm.surjective.comp Q.restriction_surjective
  have hk : RingHom.ker r.toAlgHom.toRingHom =
      rationalStabilizerIdeal P.adjoint.coact (Q.grading : ℂ ⊗[ℝ] g) := by
    refine Eq.trans ?_ Q.restriction_kernel
    ext a
    change e.symm (Q.restriction a) = 0 ↔ Q.restriction a = 0
    exact map_eq_zero_iff _ e.symm.injective
  exact ⟨D,d,hD,presentStabilizer Q r hs hk,weaklyGoodAt_presentStabilizer Q r hs hk ha X hi hQ⟩

/-- A proper weakly good realization has one with a compact Levi defined
over the real numbers. The same algebraic module occurs on the ambient side. -/
theorem real_levi_realization (hP : P.AdjointDefinedOverReal)
    (X : HC.{0} (ambient P ha)) (hi : Simple X)
    (h : HasProperWeaklyGoodRangeRealization (ambientPresentation P ha) X) :
    letI := ambientPresentation P ha
    ∃ (D : Type) (d : CommRing D) (_ : @HopfAlgebra ℝ D _ d.toSemiring)
      (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] D))
      (hd : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] D)),
      letI := restrictedPresentation Q hd
      ∃ (Z : Representations.{0} Q.leviPair) (μ : Module.Dual ℂ Q.C.h),
        Z.IsHarishChandra ∧ Z.IsIrreducible ∧ Q.HasLeviInfinitesimalCharacter Z μ ∧
        (∀ β, 0 ≤ Q.shiftedPairing μ β) ∧
        Q.IsCohomologicallyInduced Q.degree Z X.obj := by
  letI := ambientPresentation P ha
  have hw := (weaklyGoodRange_iff ha X).mp h
  obtain ⟨D,d,hD,Q,hd,hQ⟩ := HasProperWeaklyGood.real_form ha hP X (hX := hi) hw
  exact ⟨D,d,hD,Q,hd,(weaklyGoodAt_iff ha X Q hd).mp hQ⟩

end ClassicalFPP.ABPTV
