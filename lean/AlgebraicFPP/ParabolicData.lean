import ClassicalFPP.SectionTenWeaklyGood
import AlgebraicFPP.WeaklyGood

/-! The parabolic data of Lemma 10.1 in the notation of Theorem 1.1. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} (Q : ProperThetaStableParabolic P B)

abbrev parabolicData : ParabolicData (ℂ ⊗[ℝ] g) where
  C := Q.C
  grading := Q.grading
  q := Q.q
  l := Q.l
  cartan_le := Q.cartan_le_levi
  le := Q.levi_le_parabolic
  π := Q.projection
  retraction := Q.projection_levis
  degree := Q.degree

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} B)

theorem stableData : (parabolicData Q).Stable (restricted Q hb) :=
  ⟨parabolicStable Q hb,leviStable Q hb,(positiveProjection Q hb).equivariant⟩

/-- The Lie data retain the inducing module, both half-sums, the one-sided
projection, the shifted coroot inequalities and the middle degree. -/
theorem weaklyGoodAt_data (X : HC.{0} (ambient P ha)) :
    WeaklyGoodAt ha X Q hb ↔
      ParabolicData.Realizes (stableData Q hb) (compactMap Q ha hb) X.obj := by
  rfl

end ClassicalFPP.ABPTV
