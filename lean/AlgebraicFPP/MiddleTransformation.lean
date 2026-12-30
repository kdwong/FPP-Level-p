import SharedGK.Comparison.CanonicalRight
import SharedGK.Comparison.MiddleComparison
import AlgebraicFPP.NormalizedComparisonNatural

/-! Naturality of the normalized Bernstein–Zuckerman comparison in the inducing module. -/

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
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5000

local notation "D" => ambientBlocks ha P
local notation "S" => leviBlocks Q hb

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

open ClassicalFPP.Representations

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary comparison induces one natural transformation on all
algebraic modules. Its component at each weakly good infinitesimal
character is invertible, without any finite-length assumption. -/
theorem exists_induction_comparison_of_ambient
    (cmp : HasAmbientComparison Q ha hb hC hB) :
    ∃ α : leftInduction Q ha hb Q.degree ⟶ rightInduction Q ha hb Q.degree,
      ∀ (Z : GK.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h),
        (letI := restrictedPresentation Q hb
         Q.HasLeviInfinitesimalCharacter Z ξ) →
        (∀ β, 0 ≤ Q.shiftedPairing ξ β) → IsIso (α.app Z) := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  letI := (D).decidable
  letI := (S).decidable
  letI := PairHecke.enoughProjectives (S).summand (S).internal (S).finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives (S).summand (S).internal (S).finite
    (Q.compactLieAtLeviGroup_preservesBracket hC)
  obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv hC
  obtain ⟨E, _⟩ := cmp ε
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let e := leftInductionIdentity Q ha hb Q.degree
  let d := rightInductionIdentity Q ha hb Q.degree
  let α := Functor.whiskerLeft Q.normalizedInductionFunctor E.hom ≫
    Functor.whiskerRight Q.normalizedOrdinaryComparison Γ
  refine ⟨e.inv ≫ α ≫ d.hom, ?_⟩
  intro Z ξ hχ hw
  have : IsIso (Q.normalizedOrdinaryComparison.app Z) :=
    Q.normalizedOrdinaryComparison_isIso hC Z ξ hw hχ
  change IsIso (e.inv.app Z ≫ (E.hom.app (Q.normalizedInductionFunctor.obj Z) ≫
    Γ.map (Q.normalizedOrdinaryComparison.app Z)) ≫ d.hom.app Z)
  infer_instance

end ClassicalFPP.ABPTV
