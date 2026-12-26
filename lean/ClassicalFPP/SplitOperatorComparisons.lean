import ClassicalFPP.SplitRelativeFlag
import ClassicalFPP.SectionFourFlagCompactComparison
import ClassicalFPP.OrdinaryCompactReciprocity

/-! Compact comparison and passage from a restriction at the identity
to a comparison of the full induced operators. -/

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


open AlgebraicKnappSteinFamily

variable {I V : Type} {b : Fin n → ℝ} {F : SplitFibre b}
    {grade : I → Fin n → ℝ} {u : V → Fin n → ℝ}
    (D : SplitFlagSeries F grade u)

local notation "g₀" => (fun a ↦ w (grade a))
local notation "λ₀" => (fun v ↦ w (u v))


namespace SplitFlagSeries

/-- The restriction to the compact realization is determined by
evaluation at the identity. -/
theorem compare_evaluations {v v' : V} {a t : I}
    (T : D.standard v a ⟶ D.standard v t)
    (T' : D.standard v' a ⟶ D.standard v' t) :
    letI := (D.standard v a).coaction
    letI := (D.standard v' a).coaction
    letI := (D.standard v t).coaction
    letI := (D.standard v' t).coaction
    ∀ (i : TauCeti.Comodule.Hom ℂ A₀ (D.standard v a).V (D.standard v' a).V)
      (j : TauCeti.Comodule.Hom ℂ A₀ (D.standard v t).V (D.standard v' t).V),
      (∀ x, D.commonEvaluation v' t (GKModule.linearMap T' (i x)) =
        D.commonEvaluation v t (GKModule.linearMap T x)) →
      (∀ y, D.commonEvaluation v' t (j y) = D.commonEvaluation v t y) →
      ∀ x, GKModule.linearMap T' (i x) = j (GKModule.linearMap T x) := by
  intro i j hi hj
  let _ := (D.standard v a).coaction
  let _ := (D.standard v' a).coaction
  let _ := (D.standard v t).coaction
  let _ := (D.standard v' t).coaction
  let f : TauCeti.Comodule.Hom ℂ A₀ (D.standard v a).V (D.standard v t).V :=
    ⟨GKModule.linearMap T, (GKModule.morphism_intertwines T).2.symm⟩
  let f' : TauCeti.Comodule.Hom ℂ A₀ (D.standard v' a).V (D.standard v' t).V :=
    ⟨GKModule.linearMap T', (GKModule.morphism_intertwines T').2.symm⟩
  have hspan : (D.induction t).parabolicData.parabolic.toSubmodule ⊔
      (P).inclusion.range.toSubmodule = ⊤ := by
    rw [(D.ordinary t).parabolic]
    exact lemma47_original_parabolic_compact_tangent_span n (grade t)
  let g := f'.comp i + (-1 : ℂ) • (j.comp f)
  have hg (x : (D.standard v a).V) : D.evaluation v' t (g x) = 0 := by
    have h : D.evaluation v' t (GKModule.linearMap T' (i x)) =
        D.evaluation v' t (j (GKModule.linearMap T x)) :=
      (D.fibre t).injective ((hi x).trans (hj (GKModule.linearMap T x)).symm)
    change D.evaluation v' t (GKModule.linearMap T' (i x) +
      (-1 : ℂ) • j (GKModule.linearMap T x)) = 0
    rw [map_add, map_smul, h, neg_one_smul, add_neg_cancel]
  have he := (D.induction t).parameterEvaluation_compactMap_eq_zero (P₀).preservesBracket
    (D.character v' t) (D.coeff t).module hspan
    (V := (D.standard v a).V) (dV := (D.standard v a).coaction) g hg
  intro x
  have h := LinearMap.congr_fun he x
  change GKModule.linearMap T' (i x) + (-1 : ℂ) • j (GKModule.linearMap T x) = 0 at h
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

end SplitFlagSeries

/-- The intertwining identity for outer induction follows from the
restriction formula after evaluating just the outer induction. -/
theorem induced_operator_of_restriction {c : Fin n → ℝ}
    (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair)
    {X Y : GKModule.{0} P} {Z Z' : GKModule.{0} (L c)}
    (e : X ≅ (N.parameterFunctor χ (P₀).preservesBracket).obj Z)
    (e' : Y ≅ (N.parameterFunctor χ (P₀).preservesBracket).obj Z')
    (T : Z ⟶ Z') (A : X ⟶ Y)
    (hA : (N.parameterEvaluation (P₀).preservesBracket χ Z').comp (GKModule.linearMap (A ≫ e'.hom)) =
      (GKModule.linearMap T).comp
        ((N.parameterEvaluation (P₀).preservesBracket χ Z).comp (GKModule.linearMap e.hom))) :
    A ≫ e'.hom = e.hom ≫ (N.parameterFunctor χ (P₀).preservesBracket).map T := by
  rw [N.parameterEvaluation_staged_factor (P₀).preservesBracket χ Z e e' T A hA]
  simp

end ClassicalFPP.SectionFour
