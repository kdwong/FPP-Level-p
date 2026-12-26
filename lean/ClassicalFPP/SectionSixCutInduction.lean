import ClassicalFPP.SectionSixCutRoots
import ClassicalFPP.SectionSixSimpleRoot
import ClassicalFPP.SectionThreeGoodRangeRealization

/-! The good-range argument for an upper interval of orthogonal contents. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionThree
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3072

namespace ClassicalFPP.SectionSix

private theorem pairing_of_cartan_eq {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L] {C C' : PositiveCartan L}
    (h : C' = C) (T : C'.h) (x : Dual ℂ C'.h)
    (hp : ∀ a : C.h.root, 0 < (a.1 (h ▸ T : C.h)).re →
      0 < ((h ▸ x : Dual ℂ C.h) (C.rootSystem.coroot a)).re) :
    ∀ a : C'.h.root, 0 < (a.1 T).re → 0 < (x (C'.rootSystem.coroot a)).re := by
  subst C
  exact hp

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B} {X : HarishChandraAction P V}

/-- The singularization conclusion of Salamanca-Riba–Vogan, Proposition 2.12,
Theorem 2.13 and Proposition 4.1(c), on the chosen fine Cartan. The equality
is for the full shifted parameter. -/
def SingularizationAt (X : HarishChandraAction P V) (Q : ProperThetaStableParabolic P B)
    (x : Dual ℂ Q.C.h) : Prop :=
  ∀ H : Q.C.h,
    (∃ T : P.kReal, (H : ℂ ⊗[ℝ] g) = Complex.I ⊗ₜ[ℝ] (T : g)) →
    (∀ a : Q.C.h.root, (a.1 H).im = 0) →
    (∀ a : Q.C.h.root, 0 ≤ (a.1 Q.grading).re → 0 ≤ (a.1 H).re) →
    nonnegativeRootSubalgebra Q.C.h H ≠ ⊤ →
    ∃ (B' : Type) (_ : CommRing B') (_ : HopfAlgebra ℂ B')
      (Q' : ProperThetaStableParabolic P B') (Z' : SelectedCohomologicalDatum Q' X)
      (e : Q'.C = Q.C), (e ▸ Q'.grading : Q.C.h) = H ∧
      (e ▸ (Z'.parameter + Q'.rhoU) : Dual ℂ Q.C.h) = x

/-- Separation gives a proper good-range realization. Both the properness
of the parabolic and the strict radical inequalities are consequences of
the contents and root coordinates. -/
theorem realization_of_separation {I E : Type} [Fintype I] [DecidableEq I]
    (e : Basis I ℂ (Dual ℂ Q.C.h)) (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots E e)
    (x : Dual ℂ Q.C.h) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ i, (e i Q.grading).re = c i)
    (hcut : ∀ t : ℝ, 0 < t → ∃ H : Q.C.h, (∃ Y : P.kReal,
      (H : ℂ ⊗[ℝ] g) = Complex.I ⊗ₜ[ℝ] (Y : g)) ∧
        ∀ i, e i H = if t ≤ c i then 1 else 0)
    (hX : X.IsIrreducible) (hs : SingularizationAt X Q x)
    (hi : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B'), GoodRangeInductionIrreducibilityStatement Q')
    (hsep : IntegralDatum.Separated c (fun i ↦ (e.repr x i).re)) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
  obtain ⟨t, h, ℓ, ht, hℓ, hlh, ⟨i, hci⟩, high, low⟩ := hsep
  obtain ⟨H, hT, cut⟩ := hcut t ht
  have hr := orthogonal_cut_real Q.C.rootSystem e he cut
  obtain ⟨a, ha⟩ := exists_negative_root_of_grading Q.C.rootSystem hr (e i)
    (by rw [cut, if_pos hci]; exact one_ne_zero)
  obtain ⟨B', _, _, Q', Z', eq, hg', hx⟩ := hs H hT hr
    (orthogonal_cut_nonnegative Q.C.rootSystem e he cut ht hc hg)
    (negative_root_proper Q.C H a ha)
  refine Z'.good_range_realization hX (hi Q') fun β ↦
    pairing_of_cartan_eq eq Q'.grading (Z'.parameter + Q'.rhoU) ?_ β.val β.property
  rw [hg', hx]
  exact orthogonal_cut_good Q.C.rootSystem e he cut x (hℓ.trans_lt hlh) hlh high low

end ClassicalFPP.SectionSix
