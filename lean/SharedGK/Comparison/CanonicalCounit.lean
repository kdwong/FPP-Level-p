import SharedGK.Modules.Basic
import SharedGK.DerivedFunctors.AdjunctionCounit
import SharedGK.Comparison.CanonicalLie

/-! Evaluation at the unit before and after determinant normalization. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (hb : IsLinearlyReductive.{0} B)

open Representations
local notation "p" => parabolicStable Q hb
local notation "π" => positiveProjection Q hb

set_option maxHeartbeats 470000 in
/-- The isomorphism of coinduction functors preserves evaluation at the unit. -/
theorem coinductionIdentity_evaluation (Z : GK.{0} (parabolic Q hb)) :
    letI := restrictedPresentation Q hb
    ∀ v : (Q.lieCoinductionFunctor.obj Z).V,
      GK.linear ((p).coinductionAdjunction.counit.app Z)
          (GK.linear ((coinductionIdentity Q hb).hom.app Z) v) =
        RationalCoinduction.evaluation.{0, 0, 0} Q.q (P := Q.ambientPair)
          (Q := Q.parabolicPair) Z Q.ambient_preservesBracket v := by
  letI := restrictedPresentation Q hb
  intro v
  let a := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  let e := lieRestrictionIso (G := Q.ambientPair) Q.parabolicPair Q.parabolic_inclusion
    Q.parabolic_adjoint
  have he := rightComparison_counit a (p).coinductionAdjunction e Z
  exact congrArg (fun f : (p).restrict.obj (Q.lieCoinductionFunctor.obj Z) ⟶ Z ↦
    GK.linear f v) he

set_option maxHeartbeats 560000 in
/-- Evaluation also agrees after determinant normalization and inflation. -/
theorem normalizedCoinductionIdentity_evaluation (Z : GK.{0} (levi Q hb)) :
    letI := restrictedPresentation Q hb
    ∀ v : (Q.normalizedCoinductionFunctor.obj Z).V,
      GK.linear ((p).coinductionAdjunction.counit.app ((π).normalizedInflation.obj Z))
          (GK.linear ((normalizedCoinductionIdentity Q hb).hom.app Z) v) =
        Q.normalizedCoinductionCounit Z v := by
  letI := restrictedPresentation Q hb
  intro v
  let f := (inflationIdentity Q hb).hom.app (Q.normalizedLevi Z) ≫
    (π).inflate.map ((determinantIdentity Q hb).hom.app Z)
  have hn := (p).coinductionAdjunction.counit.naturality f
  have hv := congrArg (fun k : (p).restrict.obj ((p).coinduce.obj
      (Q.normalizedParabolic Z)) ⟶ (π).normalizedInflation.obj Z ↦
    GK.linear k (GK.linear ((coinductionIdentity Q hb).hom.app (Q.normalizedParabolic Z)) v)) hn
  exact hv.trans (coinductionIdentity_evaluation Q hb (Q.normalizedParabolic Z) v)

end ClassicalFPP.ABPTV
