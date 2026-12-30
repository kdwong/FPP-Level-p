import ClassicalFPP.SectionFourTrivialCompactEvaluationExtensionality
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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

private theorem compare_compact_operators
    {A B g l W : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l] [AddCommGroup W] [Module ℂ W]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {X X' Y : Representations.{0} P}
    (T : X ⟶ Y) (T' : X' ⟶ (N.parameterFunctor χ hP).obj Z)
    (E : Z.V ≃ₗ[ℂ] W) (e : Y.V →ₗ[ℂ] W) :
    ∀ (i : RationalComodule.homSpace X.coaction X'.coaction)
      (j : RationalComodule.homSpace Y.coaction ((N.parameterFunctor χ hP).obj Z).coaction),
      (∀ x, E (N.parameterEvaluation hP χ Z (Representations.linearMap T' (i x))) =
        e (Representations.linearMap T x)) →
      (∀ y, E (N.parameterEvaluation hP χ Z (j y)) = e y) →
      ∀ x, Representations.linearMap T' (i x) = j (Representations.linearMap T x) := by
  let Y' := (N.parameterFunctor χ hP).obj Z
  letI := X.coaction
  letI := X'.coaction
  letI := Y.coaction
  letI := Y'.coaction
  intro i j hi hj
  let f := Representations.toComoduleHom (Representations.morphism_intertwines T)
  let f' := Representations.toComoduleHom (Representations.morphism_intertwines T')
  have h := N.parameterEvaluationCompactHom_ext hP χ Z hspan X.coaction
    (f'.comp i) (j.comp f) (fun x ↦
      E.injective ((hi x).trans (hj (Representations.linearMap T x)).symm))
  exact fun x ↦ DFunLike.congr_fun h x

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
      (∀ x, D.commonEvaluation v' t (Representations.linearMap T' (i x)) =
        D.commonEvaluation v t (Representations.linearMap T x)) →
      (∀ y, D.commonEvaluation v' t (j y) = D.commonEvaluation v t y) →
      ∀ x, Representations.linearMap T' (i x) = j (Representations.linearMap T x) := by
  have hspan : (D.induction t).parabolicData.parabolic.toSubmodule ⊔
      (P).inclusion.range.toSubmodule = ⊤ := by
    rw [(D.ordinary t).parabolic]
    exact lemma47_original_parabolic_compact_tangent_span n (grade t)
  exact compare_compact_operators (D.induction t) (P₀).preservesBracket
    (D.character v' t) (D.coeff t).module hspan T T' (D.fibre t) (D.commonEvaluation v t)

end SplitFlagSeries

/-- The intertwining identity for outer induction follows from the
restriction formula after evaluating just the outer induction. -/
theorem induced_operator_of_restriction {c : Fin n → ℝ}
    (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair)
    {X Y : Representations.{0} P} {Z Z' : Representations.{0} (L c)}
    (e : X ≅ (N.parameterFunctor χ (P₀).preservesBracket).obj Z)
    (e' : Y ≅ (N.parameterFunctor χ (P₀).preservesBracket).obj Z')
    (T : Z ⟶ Z') (A : X ⟶ Y)
    (hA : (N.parameterEvaluation (P₀).preservesBracket χ Z').comp (Representations.linearMap (A ≫ e'.hom)) =
      (Representations.linearMap T).comp
        ((N.parameterEvaluation (P₀).preservesBracket χ Z).comp (Representations.linearMap e.hom))) :
    A ≫ e'.hom = e.hom ≫ (N.parameterFunctor χ (P₀).preservesBracket).map T := by
  exact (Iso.eq_comp_inv e').mp
    ((N.parameterEvaluation_staged_factor (P₀).preservesBracket χ Z e e' T A hA).trans
      (Category.assoc e.hom ((N.parameterFunctor χ (P₀).preservesBracket).map T) e'.inv).symm)

end ClassicalFPP.SectionFour
