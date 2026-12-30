import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionSixCutInduction

/-! Good-range induction for orthogonal groups. -/

noncomputable section
open Module LieAlgebra Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.ABPTV
open ClassicalFPP.SectionThree ClassicalFPP.SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- The good-range irreducibility theorem of Section 3, for every
proper θ-stable parabolic of the given pair. -/
abbrev GoodRangeIrreducibility (P : CartanPair A g)
    [R : P.pairCoordinates.Presentation] : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation],
      GoodRangeInductionIrreducibilityStatement Q

variable {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (X : HC.{0} ρP.pair) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

/-- A separated set of contents yields a proper weakly good realization
of the original Harish–Chandra module. -/
theorem orthogonal_action_separation {I E : Type} [Fintype I] [DecidableEq I]
    (x : Dual ℂ Q.C.h)
    (e : Basis I ℂ (Dual ℂ Q.C.h))
    (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots E e)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hg : ∀ i, (e i Q.grading).re = c i)
    (hcut : ∀ t : ℝ, 0 < t → ∃ H : Q.C.h, (∃ Y : P.kReal,
      (H : ℂ ⊗[ℝ] g) = Complex.I ⊗ₜ[ℝ] (Y : g)) ∧
        ∀ i, e i H = if t ≤ c i then 1 else 0)
    (hX : (inCoordinates ρP X).IsIrreducible) (hi : GoodRangeIrreducibility P)
    (hs : SingularizationAt X Q x)
    (sep : IntegralDatum.Separated c (fun i ↦ (e.repr x i).re)) :
    HasProperWeaklyGoodRangeRealization ρP X :=
  (realization_of_separation e he x c hc hg hcut hX hs hi sep).2

end ClassicalFPP.ABPTV
