import ClassicalFPP.SplitFlagSeries
import ClassicalFPP.SectionFourZeroSignFlagInduction

/-! The diagonal character and the compact identifications on minimal flags. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates

def minimalFibre (d : Fin n → ℝ) (Z : Representations.{0} (zeroSignCartanPair n)) :
    SplitFibre d where
  C := ZeroSignCoordinateAlgebra n
  h := _
  pair := zeroSignCartanPair n
  compact := zeroSignRestriction n
  projection := 0
  module := Z

variable {d b : Fin n → ℝ} (Z : Representations.{0} (zeroSignCartanPair n))

theorem minimalFibre_identifies (hb : Function.Injective (w b))
    (hd : Function.Injective (w d)) :
    (minimalFibre b Z).Identifies (minimalFibre d Z) (LinearEquiv.refl ℂ Z.V) := by
  refine ⟨fun _ _ ↦ hb.eq_iff.trans hd.eq_iff.symm,
    fun q ↦ ⟨q, rfl, fun _ ↦ rfl⟩, fun _ _ _ _ ↦ rfl⟩

theorem minimalFibre_induction (d : Fin n → ℝ) :
    (minimalFibre d Z).Induction (zeroSignFlagNormalizedData d) := by
  exact ⟨rfl, rfl, fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i⟩

open OrdinaryInduction.ZeroFinePrincipalData

theorem minimalFibre_exponent (hd : Function.Injective (w d))
    (ν : Module.Dual ℂ (Fin n → ℂ)) (hν : ∀ i, (splitCoordinate ν i).im = 0) :
    SplitExponent (D := minimalFibre d Z) (zeroSignFlagNormalizedData d)
      (zeroSignFlagParameter d hd ν) (fun i ↦ (splitCoordinate ν i).re) := by
  refine ⟨fun i k h ↦ congrArg _ (hd h), rfl, ?_⟩
  intro X
  let z := zeroSignFlagDiagonal d hd X
  change ν z = ∑ i : Fin n, ((splitCoordinate ν i).re : ℂ) * z i
  have hz : (∑ i, z i • Pi.single i (1 : ℂ)) = z := by
    funext k
    simp [Pi.single_apply]
  conv_lhs => rw [← hz]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ((splitCoordinate ν i).re : ℂ) = ν (Pi.single i 1) :=
    Complex.ext rfl (by exact (hν i).symm)
  rw [map_smul, hi, smul_eq_mul, mul_comm]

/-- The coefficient and its compact evaluation remain in a single
space for every real parameter and every regular signed ordering. -/
def minimalSplitSeries {V : Type}
    (hb : Function.Injective (w b))
    (ν : V → Module.Dual ℂ (Fin n → ℂ))
    (hν : ∀ v i, (splitCoordinate (ν v) i).im = 0) :
    SplitFlagSeries (minimalFibre b Z)
      (fun a : {d : Fin n → ℝ // Function.Injective (w d)} ↦ a.val)
      (fun v i ↦ (splitCoordinate (ν v) i).re) where
  coeff a := minimalFibre a.val Z
  fibre _ := LinearEquiv.refl ℂ Z.V
  same a := minimalFibre_identifies Z hb a.property
  induction a := zeroSignFlagNormalizedData a.val
  ordinary a := minimalFibre_induction Z a.val
  character v a := zeroSignFlagParameter a.val a.property (ν v)
  exponent v a := minimalFibre_exponent Z a.property (ν v) (hν v)

end ClassicalFPP.SectionFour
