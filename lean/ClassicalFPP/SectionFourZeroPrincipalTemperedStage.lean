import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourZeroPrincipalStageData

/-! The zero-parameter standard module over the coarse split Levi. -/

noncomputable section

open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (c : Fin n → ℝ)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c

private local instance : Module.Free ℂ C := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ C := Module.Flat.of_free
private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free

local notation "L" => lemma47OriginalSplitLeviLie n c
local notation "P" => lemma47SplitLeviPair c
local notation "r" => lemma47SplitCompactComplexRestriction c
local notation "s" => zeroSignRestriction n

local notation "S" => zeroPrincipalStageParabolic c

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)

section Comparison

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "p" => lemma47OriginalSplitParabolicLie n c
local notation "K" => originalSymplecticCartanPair n
local notation "N" => zeroOrdinaryNormalizedData n
local notation "F" => lemma47SplitNormalizedData c
local notation "M" => zeroPrincipalStageNormalizedData c f hf

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor

private theorem zeroPrincipalStage_relativeSplit (T : Finset (Fin n))
    (h : ∀ (i j : Fin n ⊕ Fin n), w c i < w c j →
      w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j) :
    RelativeSplitInduction (zeroPrincipalSplitGrading n) c (M)
      (zeroPrincipalStageZeroCharacter c f hf) (centralSubsetSignModule T) := by
  refine ⟨h, ?_, ⟨0, ?_, ?_⟩, rfl, ?_⟩
  · change (zeroSplitParabolic n).comap (L).incl = _
    rw [zeroPrincipal_parabolic_eq_splitFlag]
  · change DiscreteSplitFibre (zeroPrincipalSplitGrading n) (zeroSignCartanPair n)
      (f.comp r) 0 (centralSubsetSignModule T)
    rw [hf]
    exact DiscreteSplitFibre.minimal zeroPrincipalSplitGrading_signed_injective _
  · intro Y X _
    exact funext fun i ↦ Fin.elim0 i
  · intro Y
    change (0 : ℂ) * (M).halfDensity.differential Y = 0
    exact zero_mul _

/-- Every finite set of vectors in a minimal induction of a sign
character at zero belongs to a finite sum of irreducible summands. -/
theorem zeroPrincipalStage_tempered_decomposition
    («S» : Finset (Fin n))
    (h : ∀ (i j : Fin n ⊕ Fin n), w c i < w c j →
      w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j) :
    (zeroPrincipalStageCoefficient c f hf (centralSubsetSignModule «S»)).LocallyFiniteSum :=
  RelativeSplitInduction.decomposition (zeroPrincipalStage_levi_preservesBracket c)
    (zeroPrincipalStage_relativeSplit c f hf «S» h)

end Comparison

end ClassicalFPP.SectionFour
