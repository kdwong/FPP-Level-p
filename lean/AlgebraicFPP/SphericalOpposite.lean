import AlgebraicFPP.Symplectic.CompactHaar

/-! Positive integration on the compact real form. -/

noncomputable section
open WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CompactMultiplicity
open RationalComodule CompactHecke SectionTen ABPTV
open private convolution_apply_right_point
  from ClassicalFPP.SectionThreeAlgebraicCompactDerivatives

variable {A K : Type} [CommRing A] [HopfAlgebra ℂ A] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]

/-- Haar integration over the compact real form is invariant under the
two actions of the complex group on regular functions. -/
theorem exists_biinvariant_positive (γ : CoordinateConjugation A)
    (p : K →* Points A) (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
    (hs : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hf : ∀ k, γ.point (p k) = p k) :
    ∃ y : Module.Dual ℂ A, y 1 = 1 ∧ IsLeftIntegral (toConv y) ∧
      (∀ u : Points A, ∀ a, y (leftTranslate u a) = y a) ∧
      (∀ u : Points A, ∀ a,
        y (atPoint u.ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) = y a) ∧
      (∀ a, a ≠ 0 → 0 < (y (γ.equiv a * a)).re) := by
  obtain ⟨y,h₁,hl,hr,_,hpos⟩ := exists_positive_compact_integral γ p hc hs hf
  obtain ⟨hl',hr'⟩ := compactCoordinateFunctional_convolution p hs y h₁ hr
  refine ⟨y,h₁,hl',hl,?_,hpos⟩
  intro u a
  rw [← convolution_apply_right_point y u a]
  change (toConv y * toConv u.ofConv.toLinearMap) a = _
  have hu : toConv u.ofConv.toLinearMap (1 : A) = 1 := map_one u.ofConv
  rw [hr',hu,one_smul] <;> rfl

end ClassicalFPP.CompactMultiplicity
