import Lean.Elab.Tactic.ElabTerm
import ClassicalFPP.SplitFlagSeries
import ClassicalFPP.SectionFourZeroPrincipalStages

/-! Transport of the discrete coefficient and the real determinant
character through associated split parabolics. -/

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

abbrev fullLeviFibre (d : Fin n → ℝ) (Z : Representations.{0} (L d)) :
    SplitFibre d where
  C := B d
  h := l d
  pair := L d
  compact := res d
  projection := LieHom.id
  module := Z

theorem fullLeviFibre_induction (d : Fin n → ℝ) (Z : Representations.{0} (L d)) :
    (fullLeviFibre d Z).Induction (lemma47SplitNormalizedData d) := by
  refine ⟨rfl, rfl, ?_⟩
  intro X Y h
  exact congrArg (lemma47OriginalSplitLeviProjection n d)
    (show (⟨X.val, X.property⟩ : par d) = Y from Subtype.ext h)

theorem splitDiagonalWeights_factor (d u : Fin n → ℝ)
    (φ : ℝ → ℂ) (hφ : ∀ t, φ (-t) = -φ t)
    (h : ∀ i, φ (d i) = (u i : ℂ)) (i : Ax) :
    φ (w d i) = (w u i : ℂ) := by
  rcases i with i | i
  · exact h i
  · change φ (-d i) = ((-u i : ℝ) : ℂ)
    rw [hφ, h, Complex.ofReal_neg]

theorem fullLeviFibre_exponent (d u : Fin n → ℝ) (Z : Representations.{0} (L d))
    (φ : ℝ → ℂ) (hφ : ∀ t, φ (-t) = -φ t)
    (h : ∀ i, φ (d i) = (u i : ℂ)) :
    SplitExponent (D := fullLeviFibre d Z) (lemma47SplitNormalizedData d)
      (zeroPrincipalStageParameter d φ) u := by
  refine ⟨?_, rfl, ?_⟩
  · intro i j hij
    apply Complex.ofReal_injective
    rw [← splitDiagonalWeights_factor d u φ hφ h, ← splitDiagonalWeights_factor d u φ hφ h, hij]
  · intro X
    refine (zeroPrincipalStageParameter_differential d φ hφ X).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun z ↦ z * ((E) X.val).val (.inl i) (.inl i)) (h i)

theorem point_comp_restriction {A B₁ B₂ : Type} [CommRing A] [CommRing B₁] [CommRing B₂]
    [HopfAlgebra ℂ A] [HopfAlgebra ℂ B₁] [HopfAlgebra ℂ B₂]
    {i : A →ₐc[ℂ] B₁} {i' : A →ₐc[ℂ] B₂} {f : B₁ →ₐc[ℂ] B₂} (h : f.comp i = i')
    (q : B₂ →ₐ[ℂ] ℂ) :
    q.comp i'.toAlgHom = (q.comp f.toAlgHom).comp i.toAlgHom := by
  subst i'
  rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] lemma47AssociatedLeviTransport

set_option maxHeartbeats 430000 in
theorem associatedLevi_identifies (b d : Fin n → ℝ)
    (hd : ∀ i j, w b i = w b j ↔ w d i = w d j)
    (f : B b →ₐc[ℂ] B d) (hf : f.comp (res b) = res d) (Z : Representations.{0} (L b)) :
    (fullLeviFibre b Z).Identifies
      (fullLeviFibre d ((lemma47AssociatedLeviTransport b d hd f hf).obj Z))
      (lemma47AssociatedLeviFibre b d hd f hf Z) := by
  refine ⟨hd, ?_, ?_⟩
  · intro q
    refine ⟨q.comp f.toAlgHom, ?_, fun z ↦ (lemma47AssociatedLevi_atPoint b d hd f hf Z q z).symm⟩
    exact point_comp_restriction hf q
  · intro X Y h z
    have hxy : lemma47AssociatedLeviLieMap b d hd X = Y := Subtype.ext h
    have haction := congrArg
      (fun y : l b ↦ (lemma47AssociatedLeviFibre b d hd f hf Z).symm (Z.action y z)) hxy
    -- The transported action is definitionally the pullback Lie action.
    run_tac Lean.Elab.Tactic.withMainContext do
      let proof := (← Lean.Meta.getLocalDeclFromUserName `haction).toExpr
      Lean.Elab.Tactic.closeMainGoal `exact proof

/-- A family with a common discrete coefficient, expressed in the
coordinates of each of the specified associated flags. -/
def associatedSplitSeries {I V : Type} (b : Fin n → ℝ) (Z : Representations.{0} (L b))
    (d : I → Fin n → ℝ) (hd : ∀ a i j, w b i = w b j ↔ w (d a) i = w (d a) j)
    (f : ∀ a, B b →ₐc[ℂ] B (d a)) (hf : ∀ a, (f a).comp (res b) = res (d a))
    (u : V → Fin n → ℝ) (φ : V → I → ℝ → ℂ)
    (hodd : ∀ v a t, φ v a (-t) = -φ v a t)
    (haxis : ∀ v a i, φ v a (d a i) = (u v i : ℂ)) :
    SplitFlagSeries (fullLeviFibre b Z) d u where
  coeff a := fullLeviFibre (d a) ((lemma47AssociatedLeviTransport b (d a) (hd a) (f a) (hf a)).obj Z)
  fibre a := lemma47AssociatedLeviFibre b (d a) (hd a) (f a) (hf a) Z
  same a := associatedLevi_identifies b (d a) (hd a) (f a) (hf a) Z
  induction a := lemma47SplitNormalizedData (d a)
  ordinary a := fullLeviFibre_induction (d a) _
  character v a := zeroPrincipalStageParameter (d a) (φ v a)
  exponent v a := fullLeviFibre_exponent (d a) (u v) _ (φ v a) (hodd v a) (haxis v a)

end ClassicalFPP.SectionFour
