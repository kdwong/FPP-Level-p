import ClassicalFPP.SplitAssociatedSeries
import ClassicalFPP.SectionFourTrivialPrescribedOriginalParameter
import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionFourTrivialPrescribedWallSequence
import ClassicalFPP.SectionFourLemma47LieBlockCoordinates

/-! Trace convention for the full Levi of a symplectic group. -/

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

/-- A function on the signed fibres is the restriction of an odd
function on the real line. This includes a possibly nonempty zero
fibre. -/
theorem exists_odd_split_character (x u : Fin n → ℝ)
    (h : ∀ a c : Ax, w x a = w x c → w u a = w u c) :
    ∃ ψ : ℝ → ℂ, (∀ z, ψ (-z) = -ψ z) ∧ ∀ i, ψ (x i) = (u i : ℂ) := by
  classical
  have hh (z : ℝ) : ∃ r : ℝ, ∀ a : Ax, w x a = z → w u a = r := by
    by_cases hz : ∃ a : Ax, w x a = z
    · obtain ⟨a, ha⟩ := hz
      exact ⟨w u a, fun c hc ↦ h c a (hc.trans ha.symm)⟩
    · exact ⟨0, fun a ha ↦ (hz ⟨a, ha⟩).elim⟩
  choose f hf using hh
  refine ⟨fun z ↦ ((f z : ℂ) - f (-z)) / 2, fun z ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rw [neg_neg]
    ring
  · dsimp only
    rw [← hf (x i) (.inl i) rfl, ← hf (-x i) (.inr i) rfl]
    change ((u i : ℂ) - ((-u i : ℝ) : ℂ)) / 2 = _
    rw [Complex.ofReal_neg]
    ring

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d)

include hd he in
theorem splitAxis_const_on_fibres (u : J → ℝ) (a c : Ax)
    (h : w (orig e d) a = w (orig e d) c) : w (orig e u) a = w (orig e u) c := by
  rw [← signedBlockGradeForm_apply, ← signedBlockGradeForm_apply,
    ← prescribedWallLabel_gradeForm, ← prescribedWallLabel_gradeForm] at h ⊢
  revert h
  cases prescribedWallLabel e a <;> cases prescribedWallLabel e c <;> intro h <;>
    simp only [WallGradeLabel.gradeForm, LinearMap.zero_apply, LinearMap.proj_apply,
      LinearMap.neg_apply, neg_inj, neg_eq_zero, zero_eq_neg] at h ⊢
  all_goals first | rfl | exact congrArg u (he h) | exact ((hd _).ne h).elim |
    exact ((hd _).ne' h).elim | exact (((neg_neg_of_pos (hd _)).trans (hd _)).ne h.symm).elim |
    exact (((neg_neg_of_pos (hd _)).trans (hd _)).ne h).elim

include hd he in
/-- Each determinant occurs once, on the positive fibre of its
original grade. The residual symplectic coordinates have exponent
zero. -/
theorem splitAxis_positive_trace (t : J → ℂ) (ht : ∀ i, conj (t i) = t i)
    (f : Ax → ℂ) :
    (∑ i : J, t i * ∑ a : lemma47SplitFibre (orig e d) (d i), f a.val) =
      ∑ a : Fin n, (((orig e (fun i ↦ (t i).re)) a : ℝ) : ℂ) * f (.inl a) := by
  conv_rhs => rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [lemma47SplitAxis, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_eq_iff_re.mp (ht i), ← Finset.mul_sum]
  congr 1
  exact (Equiv.sum_comp (lemma47PositiveSplitFibreEquiv I e d hd he i) (fun a ↦ f a.val)).symm

include hd he in
/-- The determinant character of each associated parabolic has
the same real exponent on the original diagonal coordinates. -/
theorem splitAxis_associated_exponent (y : Fin n → ℝ)
    (hpart : ∀ a c, w y a = w y c ↔ w (orig e d) a = w (orig e d) c)
    (Z : Representations.{0} (L y)) (t : J → ℂ) (ht : ∀ i, conj (t i) = t i) :
    SplitExponent (D := fullLeviFibre y Z) (lemma47SplitNormalizedData y)
      (lemma47AssociatedDeterminantParameters e y t) (orig e (fun i ↦ (t i).re)) := by
  refine ⟨fun a c h ↦ splitAxis_const_on_fibres e d hd he _ a c ((hpart a c).mp h), rfl, ?_⟩
  intro X
  refine (lemma47AssociatedDeterminantParameters_differential e d y t X hpart).trans ?_
  exact splitAxis_positive_trace e d hd he t ht (fun a ↦ ((E) X.val).val a a)

end ClassicalFPP.SectionFour
