import SharedGK.Modules.Basic
import AlgebraicFPP.AngularVariation

/-! Every functional on a split Cartan lifts to a principal-series parameter. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate

namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction OrdinaryInduction.Angular SectionSix ABPTV InnerConjugacy
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)

local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g

variable (H : ℂ ⊗[ℝ] g) [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "M" => splitLevi P H
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

variable (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

include hc in
theorem splitVariation_surjective (hs : ∀ Y : C.h, (θ) Y.val = -Y.val) :
    Function.Surjective (splitVariation P H C hc) := by
  apply LinearMap.dualMap_surjective_of_injective
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro Y hY
  let U := cartanToLevi H C hc Y
  have hm : U ∈ LinearMap.range (M).inclusion.toLinearMap := by
    rw [← Submodule.ker_mkQ (LinearMap.range (M).inclusion.toLinearMap)]
    exact hY
  obtain ⟨D,hD⟩ := hm
  have hk : U.val ∈ P.k := by
    rw [← hD, ← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact ⟨_,rfl⟩
  have he : (θ) Y.val = Y.val := (cartan_compact_iff_complexTheta_fixed P _).mp hk
  have hy : -Y = Y := Subtype.ext ((hs Y).symm.trans he)
  have h₂ : (2 : ℂ) • Y = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hy
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

end ClassicalFPP.OrdinaryGrading
