import ClassicalFPP.SectionTenHaarPositive
import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.RationalCompactForms
import Batteries.Tactic.OpenPrivate

/-! Normalized integration over a compact real form. -/
noncomputable section
open WithConv MeasureTheory TopologicalSpace
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule CompactHecke SectionTen ABPTV
open private convolution_apply_right_point
  from ClassicalFPP.SectionThreeAlgebraicCompactDerivatives

variable {A K : Type} [CommRing A] [HopfAlgebra ℂ A] [Group K]
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  (γ : CoordinateConjugation A) (p : K →* Points A)
  (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
  (hs : SeparatingPointFamily fun k ↦ (p k).ofConv)
  (hf : ∀ k, γ.point (p k) = p k)

include hc hs hf in
/-- The normalized integral is invariant under translations on both
sides and is strictly positive on nonzero Hermitian squares. -/
theorem exists_positive_compact_integral :
    ∃ y : A →ₗ[ℂ] ℂ, y 1 = 1 ∧ (∀ u : Points A, ∀ x, y (leftTranslate u x) = y x) ∧
      (∀ k a, y (atPoint (p k).ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) = y a) ∧
      (∀ a, y (γ.equiv a) = conj (y a)) ∧ (∀ a ≠ 0, 0 < (y (γ.equiv a * a)).re) := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  have hA : AlgebraicPointsSeparate A := fun a b h ↦ hs a b fun k ↦ h (p k).ofConv
  have hstar (k : K) (a : A) : (p k).ofConv (γ.equiv a) = conj ((p k).ofConv a) := by
    have h := congrArg (fun f : Points A ↦ f.ofConv a) (hf k)
    change conj ((p k).ofConv (γ.equiv a)) = (p k).ofConv a at h
    exact (Complex.conj_conj _).symm.trans (congrArg conj h)
  let y := (compactIntegral p hc).ofConv
  have hl := compactIntegral_isLeftIntegral p hc hs
  have hr : IsRightIntegral (compactIntegral p hc) := by
    have hred : IsLinearlyReductive.{0} A := isLinearlyReductive_of_compactPoints p hc hs
    obtain ⟨D⟩ := nonempty_finiteCoalgebraDecomposition hA hred
    let _ := D.decidable
    rw [leftIntegral_eq D.summand D.internal D.trivial D.trivial_eq _ hl,
      compactIntegral_one, one_smul]
    exact integralAtTrivial_right D.summand D.internal D.trivial D.trivial_eq
  refine ⟨y, compactIntegral_one p hc, (integral_iff hA y).mp hl, ?_, ?_,
    haar_positive γ p hc hs hstar⟩
  · intro k a
    rw [← convolution_apply_right_point y (p k) a]
    change (compactIntegral p hc * toConv (p k).ofConv.toLinearMap) a = _
    have hu : toConv (p k).ofConv.toLinearMap (1 : A) = 1 := map_one (p k).ofConv
    rw [hr, hu, one_smul] <;> rfl
  · intro a
    let μ : Measure K :=
      Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K)
    change (∫ t, (p t).ofConv (γ.equiv a) ∂μ) = conj (∫ t, (p t).ofConv a ∂μ)
    simp_rw [hstar]
    exact integral_conj

include hc hs hf in
/-- The conjugation-invariant form on a finite rational module is
obtained by averaging any positive form over the compact points. -/
theorem exists_compact_fibre_form {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : TauCeti.Comodule ℂ A V) :
    ∃ b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ u : Points A, ∀ x y, b (atPoint (γ.point u).ofConv c x) (atPoint u.ofConv c y) = b x y := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  obtain ⟨b, hb, hi, hp⟩ := exists_positive_invariant_form_of_compactPoints p hc c
  exact ⟨b, hb, hp, hermitian_at_complexPoints_of_fixedPoints γ c b (fun k ↦ p k) hs hf hi⟩

end ClassicalFPP.CompactMultiplicity
