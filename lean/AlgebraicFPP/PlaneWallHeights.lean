import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingParameter
import AlgebraicFPP.PlaneWallNormal

/-! The factor two in the relative rank-one character, including the short wall. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

open Wall
variable {p q : Fin r ⊕ Fin r}

theorem H_side (p : Ix) : F.H (side p) = (orient p:ℂ) • F.axis (ax p) := by
  rw [F.expand (side p)]
  simp [side,Pi.single_apply,apply_ite Complex.ofReal,ite_smul]

theorem H_normal (p q : Ix) : F.H (normal p q) =
    (orient q:ℂ) • F.axis (ax q) - (orient p:ℂ) • F.axis (ax p) := by
  rw [← F.H_side,← F.H_side,F.expand (normal p q),F.expand (side q),F.expand (side p)]
  simp only [normal,Pi.sub_apply,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]

variable (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)

include hs ho hn
theorem axis_pairing (x : Fin r → ℝ) (i : Fin r) :
    (2 * n⁻¹) * κ (F.H x) (F.axis i) = 2 * (x i:ℂ) := by
  have hne : n ≠ 0 := hn i ▸ F.length_ne hs i
  rw [F.expand x,map_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,LinearMap.smul_apply,smul_eq_mul,hn]
    field_simp
  · intro j _ hj
    rw [map_smul,LinearMap.smul_apply,ho j i hj,smul_zero]
  simp

theorem normal_pairing (x : Fin r → ℝ) (p q : Ix) :
    (2 * n⁻¹) * κ (F.H x) (F.H (normal p q)) = 2 * ((w x q - w x p:ℝ):ℂ) := by
  rw [F.H_normal,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_sub,
    mul_left_comm _ (orient q:ℂ),mul_left_comm _ (orient p:ℂ),
    F.axis_pairing hs ho hn,F.axis_pairing hs ho hn,entry,entry,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem exchange_height (x y : Fin r → ℝ) (he : w y p = w y q) :
    (2 * n⁻¹) * κ (F.H x) (F.H (normal p q)) -
      (2 * n⁻¹) * κ (F.H y) (F.H (normal p q)) = 2 * ((w x q - w x p:ℝ):ℂ) := by
  rw [F.normal_pairing hs ho hn,F.normal_pairing hs ho hn,he,sub_self,
    Complex.ofReal_zero,mul_zero,sub_zero]

theorem end_height (x : Fin r → ℝ) (i : Fin r) :
    (2 * n⁻¹) * κ (F.H x) (F.H (Pi.single i 1)) -
      (2 * n⁻¹) * κ (F.H (Wall.center x (Pi.single i 1) (x i))) (F.H (Pi.single i 1)) = 2 * (x i:ℂ) := by
  change _ * κ _ (F.axis i) - _ * κ _ (F.axis i) = _
  rw [F.axis_pairing hs ho hn,F.axis_pairing hs ho hn]
  simp [Wall.center]

#print axioms exchange_height
#print axioms end_height
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
