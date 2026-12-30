import ClassicalFPP.SplitRelativeFlag

/-! The positive intertwiner on a tempered inducing summand and its
inclusion in an opposite standard module. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {d c u : Fin n → ℝ} {D : SplitFibre d}
    {N N' : NormalizedData (originalSymplecticCartanPair n).pairCoordinates (lemma47SplitLeviPair c)}
    {χ : PairCharacter N.parabolicData.parabolicPair}
    {χ' : PairCharacter N'.parabolicData.parabolicPair}

local notation "G" => N.parameterFunctor χ (P₀).preservesBracket
local notation "G'" => N'.parameterFunctor χ' (P₀).preservesBracket

/-- The Langlands image theorem for a strictly positive split induction.
The irreducible tempered coefficient is exhibited as a summand of
unitary induction at zero. The two ordinary parabolics have the same
Levi and opposite radicals, and both carry the *same* real twist.

Adams--van Leeuwen--Trapa--Vogan, *Unitary representations of real
reductive groups*, Theorem 6.1 and (6.4), Proposition 6.6(2) and
Proposition 14.2 at t = 1, pp. 31--34, 83--85. The latter gives
uniqueness up to scalar and identifies the image with the Langlands
quotient. The parameter on the coarse Levi is strictly positive on
the radical. It need not be strictly positive on the fine radical.
https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf -/
def PositiveSplitIntertwinerStatement : Prop :=
  ∀ {n : ℕ} {d c u : Fin n → ℝ} {D : SplitFibre d}
    {N N' : NormalizedData (originalSymplecticCartanPair n).pairCoordinates (lemma47SplitLeviPair c)}
    {χ : PairCharacter N.parabolicData.parabolicPair}
    {χ' : PairCharacter N'.parabolicData.parabolicPair}
    (R : SplitStage D c)
    (hR : RelativeSplitInduction d c R.data R.twist D.module)
    (hN : SplitOuter c c u N χ) (hN' : SplitOuter c (-c) u N' χ')
    (hpos : ∀ i j, splitDiagonalWeights (R := ℝ) c i < splitDiagonalWeights (R := ℝ) c j ↔
      splitDiagonalWeights (R := ℝ) u i < splitDiagonalWeights (R := ℝ) u j)
    {T : Representations.{0} (lemma47SplitLeviPair c)} (incl : T ⟶ R.standard)
    (hs : ∃ q : R.standard ⟶ T, incl ≫ q = 𝟙 T)
    (ht : T.IsIrreducible) (a : (N.parameterFunctor χ (originalSymplecticCartanPair n).preservesBracket).obj T ⟶
      (N'.parameterFunctor χ' (originalSymplecticCartanPair n).preservesBracket).obj T) (ha : a ≠ 0),
    SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n) a

/-- Naturality of a standard long operator on a direct summand.
The intermediate comparison of parabolics inside the zero Levi may
move the summand. Its effect is absorbed in the last injection. -/
def OnOppositeSummands (R : SplitStage D c)
    (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair)
    (u : Fin n → ℝ) {Y : Representations.{0} P} (T : (N.parameterFunctor χ (P₀).preservesBracket).obj R.standard ⟶ Y) : Prop :=
  ∃ (N' : NormalizedData P (L c)) (χ' : PairCharacter N'.parabolicData.parabolicPair),
    SplitOuter c (-c) u N' χ' ∧
      ∀ {U : Representations.{0} (L c)} (i : U ⟶ R.standard),
        (∃ q : R.standard ⟶ U, i ≫ q = 𝟙 U) → U.IsIrreducible →
        ∃ (a : (N.parameterFunctor χ (P₀).preservesBracket).obj U ⟶ (N'.parameterFunctor χ' (P₀).preservesBracket).obj U)
          (j : (N'.parameterFunctor χ' (P₀).preservesBracket).obj U ⟶ Y),
          a ≠ 0 ∧ Function.Injective (Representations.linearMap j) ∧ (N.parameterFunctor χ (P₀).preservesBracket).map i ≫ T = a ≫ j

/-- On each summand the kernel and all lowest types are unchanged by
the final inclusion in the opposite standard representation. -/
theorem OnOppositeSummands.positive
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {R : SplitStage D c} {Y : Representations.{0} P}
    {T : (G).obj R.standard ⟶ Y} (hf : OnOppositeSummands R N χ u T)
    (hR : RelativeSplitInduction d c R.data R.twist D.module)
    (hN : SplitOuter c c u N χ) (hpos : ∀ i j, w c i < w c j ↔ w u i < w u j)
    {U : Representations.{0} (L c)} (i : U ⟶ R.standard)
    (hs : ∃ q : R.standard ⟶ U, i ≫ q = 𝟙 U) (hi : U.IsIrreducible) :
    SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n) ((G).map i ≫ T) := by
  refine hf.elim fun N' h' ↦ h'.elim fun χ' hχ ↦ ?_
  have hN' := hχ.1
  refine (hχ.2 i hs hi).elim fun a ha' ↦ ha'.elim fun j hj' ↦ ?_
  have ha := hj'.1
  have hj := hj'.2.1
  have h := hj'.2.2
  have hp := (hSplitImage R hR hN hN' hpos i hs hi a ha).comp_injective j hj
  exact Eq.mpr (congrArg (fun f : (G).obj U ⟶ Y ↦
    SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n) f) h) hp

/-- A bicone supplies the required retraction, including for repeated
isomorphism classes of irreducible constituents. -/
theorem OnOppositeSummands.bicone
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {R : SplitStage D c} {Y : Representations.{0} P}
    {T : (G).obj R.standard ⟶ Y} (hf : OnOppositeSummands R N χ u T)
    (hR : RelativeSplitInduction d c R.data R.twist D.module)
    (hN : SplitOuter c c u N χ) (hpos : ∀ i j, w c i < w c j ↔ w u i < w u j)
    {k : ℕ} {U : Fin k → Representations.{0} (L c)}
    (b : Bicone U) (hi : ∀ i, (U i).IsIrreducible) (e : R.standard ≅ b.pt) (t : Fin k) :
    SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n)
      ((G).map (b.ι t ≫ e.inv) ≫ T) := by
  refine hf.positive (hSplitImage := hSplitImage) hR hN hpos _ ⟨e.hom ≫ b.π t, ?_⟩ (hi t)
  simp

end ClassicalFPP.SectionFour
