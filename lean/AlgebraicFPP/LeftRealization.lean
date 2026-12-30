import AlgebraicFPP.WeaklyGood
import SharedGK.Comparison.CanonicalLeft

/-! Proper realizations by normalized left induction in the weakly good range. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (X : HC.{0} (ambient P ha)) [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)

local notation "T" => restrictedPresentation Q hb

/-- The inducing object belongs to the Harish–Chandra subcategory.
The isomorphism is taken in the category of all algebraic modules. -/
def LeftWeaklyGoodAt : Prop :=
  letI := T
  ∃ (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h), Simple Z ∧
    Q.HasLeviInfinitesimalCharacter Z.obj ξ ∧
    (∀ β, 0 ≤ Q.shiftedPairing ξ β) ∧
    Nonempty (X.obj ≅ (leftInduction Q ha hb Q.degree).obj Z.obj)

/-- A proper weakly good realization allows every proper θ-stable parabolic. -/
def HasProperLeftWeaklyGood : Prop :=
  ∃ (B : Type) (hB : CommRing B) (_hHopf : @HopfAlgebra ℂ B _ hB.toSemiring)
    (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
    LeftWeaklyGoodAt ha X Q hb

end ClassicalFPP.ABPTV
