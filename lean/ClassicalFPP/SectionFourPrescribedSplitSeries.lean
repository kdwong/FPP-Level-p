import ClassicalFPP.SectionFourSplitDeterminantExponents
import ClassicalFPP.SectionFourTrivialPrescribedStandardEndpoints

/-! Transport of the enlarged coefficient at each associated flag. -/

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
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)

theorem AssociatedFineCoefficient.identifies (e : Fin m ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
    {y : Fin n → ℝ}
    {hpart : ∀ a c, w y a = w y c ↔ w (orig e d) a = w (orig e d) c}
    {Z : Representations.{0} (L (orig e d))} (U : AssociatedFineCoefficient e d y hpart Z) :
    (fullLeviFibre (orig e d) Z).Identifies (fullLeviFibre y U.inducing) U.equiv.symm := by
  refine ⟨fun a c ↦ (hpart a c).symm, ?_, ?_⟩
  · intro q
    exact ⟨q.comp U.compact.toBialgHom.toAlgHom,
      point_comp_restriction U.restriction q, U.atPoint e d q⟩
  · intro X Y h z
    have hxy : samePartitionLeviHom (orig e d) y hpart X = Y := Subtype.ext h
    have he := (U.lie X z).symm
    rw [hxy] at he
    exact he

theorem plateauTrivialLineParameters_real (S : Finset (Fin b)) (t : J → ℂ)
    (ht : ∀ i, conj (t i) = t i) (v : ℝ) (i : J) :
    conj (plateauTrivialLineParameters S t v i) = plateauTrivialLineParameters S t v i := by
  rcases i with i|i|i <;> simp [plateauTrivialLineParameters, ht, apply_ite]
  split <;> simp_all

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)

local notation "x" => (orig e d)
local notation "N" => (complementaryWallTimes x (axes e S)).card
local notation "Flag" => Option (Fin (N + 1))
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, le_refl _⟩ : Ray)
local notation "g" => prescribedComplementaryFlags e d S s
local notation "Cf" => prescribedFineCoefficient e d hd he S s href Z
local notation "part" => prescribedComplementaryFlags_associated e d S s href
local notation "Std" => prescribedComplementaryStandardModule e d hd he S s href Z t
local notation "ev" => prescribedComplementaryNativeEvaluation e d hd he S s href Z t

/-- The common exponent in the original frame. It is independent
of the choice of a chamber of the complementary arrangement. -/
def prescribedSplitExponent (v : Ray) : Fin n → ℝ :=
  orig e (fun i ↦ (plateauTrivialLineParameters S t (v.val : ℂ) i).re)

local notation "u" => prescribedSplitExponent e S t

include hd he ht in
theorem prescribed_split_exponent (v : Ray) (a : Flag) :
    SplitExponent (D := fullLeviFibre (g a) (Cf a).inducing)
      (lemma47SplitNormalizedData (g a))
      (lemma47SplitDeterminantParameters (g a) (prescribedFineDeterminantGrades e d S s a)
        (plateauTrivialLineParameters S t (v.val : ℂ))) (u v) := by
  have hχ : lemma47AssociatedDeterminantParameters e (g a)
      (plateauTrivialLineParameters S t (v.val : ℂ)) =
      lemma47SplitDeterminantParameters (g a) (prescribedFineDeterminantGrades e d S s a)
        (plateauTrivialLineParameters S t (v.val : ℂ)) := by
    cases a with
    | none => exact lemma47AssociatedDeterminantParameters_original e d _
    | some i => rfl
  rw [← hχ]
  exact splitAxis_associated_exponent e d hd he (g a) (part a) (Cf a).inducing _
    (plateauTrivialLineParameters_real S t ht v.val)

include hd he ht in
/-- The entire sequence, including the original and opposite
parabolics, as an ordinary real family. -/
def prescribedSplitSeries : SplitFlagSeries (fullLeviFibre x Z) g u where
  coeff a := fullLeviFibre (g a) (Cf a).inducing
  fibre a := (Cf a).equiv.symm
  same a := (Cf a).identifies e d
  induction a := lemma47SplitNormalizedData (g a)
  ordinary a := fullLeviFibre_induction (g a) _
  character v a := lemma47SplitDeterminantParameters (g a) (prescribedFineDeterminantGrades e d S s a)
    (plateauTrivialLineParameters S t (v.val : ℂ))
  exponent := prescribed_split_exponent e d hd he S s href Z t ht

end ClassicalFPP.SectionFour
