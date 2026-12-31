import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCartanParameters
import AlgebraicFPP.PlaneTemperedQuotient
import AlgebraicFPP.TemperedCommutantOrientation
import ClassicalFPP.CompactTypeTransport
import ClassicalFPP.OrdinaryNormalizedData

/-! A common positive exponent is removed before inducing in the
corresponding general linear block. Theorems 6.1, (6.4), 6.6(2) of
Adams, van Leeuwen, Trapa and Vogan apply *before* imposing the
product determinant condition. The commuting-algebra theorem at zero
then excludes any complementary summand. -/

noncomputable section
open CategoryTheory Module Representation Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionSeven.PlaneCartan
open Representations RationalComodule OrdinaryInduction

variable {ι δ : Type}

/-- Angular differential on the two ordered eigenlines, with the
common real character removed. -/
def weight (d : ι → ℤ) (a : Axis ι) : ℝ := compact (fun i ↦ (d i : ℝ) / 2) a

theorem weight_angular (l : ι → ℕ) :
    weight (angular l) = parameter l 0 := by
  funext a
  simp [weight, angular, parameter, centre, split]

/-- Conditions on the roots of a product of linear blocks. Since the
imaginary inequalities are strict there is no singular imaginary
condition. The nonexistence of real roots dispenses with their parity
condition. Both assertions concern the Cartan of the full product. -/
def RegularImaginary (blocks : ι → δ) (d : ι → ℤ) : Prop :=
  ∀ a b : Axis ι, blocks a.1 = blocks b.1 → a ≠ b →
    (¬ ∀ t, compact t a = compact t b) ∧
    ((∀ z, split z a = split z b) → a.2 = true →
      0 < weight d a - weight d b)

theorem regular_angular (blocks : ι → δ) (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) :
    RegularImaginary blocks (angular l) := by
  unfold RegularImaginary
  rw [weight_angular]
  exact linear_roots blocks l hl 0

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]

/-- The consequences of the classification on one standard module.
Uniqueness is required only up to isomorphism. No uniqueness of the
quotient map and no simplicity of the standard module are assumed. -/
def QuotientAndLowest (X : Representations.{0} P) : Prop :=
  ∃ (Y : Representations.{0} P) (q : X ⟶ Y) (μ : CompactType A),
    Function.Surjective (linearMap q) ∧ Y.IsIrreducible ∧
    (∀ {Z : Representations.{0} P} (p : X ⟶ Z),
      Function.Surjective (linearMap p) → Z.IsIrreducible → Nonempty (Y ≅ Z)) ∧
    (letI := μ.action; letI := X.coaction
      finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) X.V) = 1) ∧
    μ.Occurs Y.coaction

/-- The lowest type from the classification occurs in each simple quotient.
As every vector survives in a simple quotient, its multiplicity forces
the unitary induction itself to be simple. -/
theorem QuotientAndLowest.simple {X : Representations.{0} P} (h : QuotientAndLowest X)
    (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (hf : FiniteDimensional ℂ (X ⟶ X))
    (hs : ∀ {Y : Representations.{0} P} (i : Y ⟶ X), Function.Injective (linearMap i) →
      ∃ p : X ⟶ Y, i ≫ p = 𝟙 Y) :
    X.IsIrreducible := by
  obtain ⟨Y,_,μ,_,_,hu,hm,ho⟩ := h
  refine (locallyFiniteSum_of_commutant X hf hs).irreducible_of_common_type hr μ.action hm ?_
  intro Z p hp hz
  obtain ⟨u⟩ := hu p hp hz
  exact (leviType_occurs_pairIso_iff u ⟨μ.dim,μ.action,μ.simple⟩).mp ho

variable {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
    {M : GKCoordinates B m} [M.Presentation]
    (N : NormalizedData P M) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (D : (ι → ℤ) → Representations.{0} M) (blocks : ι → δ)

/-- The full zero-twist induction in Lemma 7.5. Here D is the discrete
coefficient indexed by its angular differential. The first input is the
standard quotient and lowest-type assertion for regular data. The other
two are the unitary commuting-algebra and retraction assertions at zero. -/
theorem equal_exponent_induction (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i)
    (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (classification : ∀ d, RegularImaginary blocks d → QuotientAndLowest ((N.functor hP).obj (D d)))
    (finite : FiniteDimensional ℂ ((N.functor hP).obj (D (angular l)) ⟶ (N.functor hP).obj (D (angular l))))
    (splitOff : ∀ {Y : Representations.{0} P} (i : Y ⟶ (N.functor hP).obj (D (angular l))),
      Function.Injective (linearMap i) → ∃ p : (N.functor hP).obj (D (angular l)) ⟶ Y, i ≫ p = 𝟙 Y) :
    ((N.functor hP).obj (D (angular l))).IsIrreducible :=
  (classification _ (regular_angular blocks l hl)).simple hr finite splitOff

end ClassicalFPP.SectionSeven.PlaneCartan

#print axioms ClassicalFPP.SectionSeven.PlaneCartan.equal_exponent_induction
