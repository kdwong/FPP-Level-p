import AlgebraicFPP.InductionInStages
import ClassicalFPP.SectionSixCutInduction

/-! The good-range consequence of spectral separation for the classical
orthogonal root systems. The realization uses the algebraic derived functor. -/
noncomputable section
open Module CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.ABPTV
open RationalComodule SectionThree SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {P : CartanPair A g}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (X : HC.{0} (ambient P ha))

/-- A separated upper segment gives a realization by a simple inducing
object on a proper Levi, in fact with all radical inequalities strict. -/
theorem orthogonal_realization_of_separation {I E : Type} [Fintype I] [DecidableEq I]
    (C : PositiveCartan (ℂ ⊗[ℝ] g)) (H₀ : C.h) (x : Dual ℂ C.h)
    (e : Basis I ℂ (Dual ℂ C.h)) (he : Set.range C.rootSystem.root = compactRowCoordinateRoots E e)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hg : ∀ i, (e i H₀).re = c i)
    (hcut : ∀ t : ℝ, 0 < t → ∃ H : C.h, (∃ Y : P.kReal,
      (H : ℂ ⊗[ℝ] g) = Complex.I ⊗ₜ[ℝ] (Y : g)) ∧
        ∀ i, e i H = if t ≤ c i then 1 else 0)
    (hX : Simple X) (hi : GoodRangeSimple (P := P) ha) (hs : OuterStages ha X C H₀ x)
    (sep : IntegralDatum.Separated c (fun i ↦ (e.repr x i).re)) : HasProperWeaklyGood ha X := by
  obtain ⟨t,h,ℓ,ht,hℓ,hlh,⟨i,hci⟩,high,low⟩ := sep
  obtain ⟨H,hT,cut⟩ := hcut t ht
  have hr := orthogonal_cut_real C.rootSystem e he cut
  obtain ⟨a,ha'⟩ := exists_negative_root_of_grading C.rootSystem hr (e i)
    (by rw [cut,if_pos hci]; exact one_ne_zero)
  exact realization_of_outer ha X C H₀ x hX hi hs H hT hr
    (orthogonal_cut_nonnegative C.rootSystem e he cut ht hc hg) (negative_root_proper C H a ha')
    (orthogonal_cut_good C.rootSystem e he cut x (hℓ.trans_lt hlh) hlh high low)

end ClassicalFPP.ABPTV
