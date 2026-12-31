import AlgebraicFPP.SelectedPlaneOrientation

/-! Selection from the commuting-algebra hypotheses at a tempered parameter. -/
noncomputable section
open CategoryTheory Representation Module Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open RationalComodule Representations
variable {A g K V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  [Group K] [AddCommGroup V] [Module ℂ V]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (X : Representations.{0} P) {χ : K →* ℤˣ} {r : K}
  {μ : Representation ℂ K V}


/-- These are exactly the two algebraic properties of unitary induction
at zero used here. They concern the full group before restriction. -/
theorem locallyFiniteSum_of_commutant
    (hf : FiniteDimensional ℂ (X ⟶ X))
    (hs : ∀ {Y : Representations.{0} P} (i : Y ⟶ X), Function.Injective (linearMap i) →
      ∃ p : X ⟶ Y, i ≫ p = 𝟙 Y) :
    X.LocallyFiniteSum := by
  intro n v
  exact ⟨X,𝟙 X,𝟙 X,Category.id_comp _,finite_sum_of_retractions hf hs,fun _ ↦ rfl⟩

include hk in
/-- On the selected constituent the splitting in Lemma 7.5 follows from
the commuting-algebra theorem, multiplicity one and the two determinant
intertwiners. The irreducibility of the full induction is unnecessary. -/
theorem lemma75_of_commutant
    (hf : FiniteDimensional ℂ (X ⟶ X))
    (hs : ∀ {Y : Representations.{0} P} (i : Y ⟶ X), Function.Injective (linearMap i) →
      ∃ p : X ⟶ Y, i ≫ p = 𝟙 Y)
    (R : Reflection χ r) (L : Orientation χ μ)
    (hm : finrank ℂ (μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ)) = 1)
    (T : Orientation χ ((pointRepresentation X.coaction).comp κ))
    (comm : ∀ Y v, T.op (X.action Y v) = X.action Y (T.op v)) :
    ∃ (Y : Representations.{0} P) (i : Y ⟶ X) (q : X ⟶ Y)
        (S : Orientation χ ((pointRepresentation Y.coaction).comp κ)),
      Y.IsIrreducible ∧ i ≫ q = 𝟙 Y ∧
      (∀ f : μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ),
        ∀ u, linearMap i (linearMap q (f u)) = f u) ∧
      (∀ y, linearMap i (S.op y) = T.op (linearMap i y)) ∧
      (∀ v, linearMap q (T.op v) = S.op (linearMap q v)) ∧ S.Splits Y.action :=
  lemma75_selected κ hk X (locallyFiniteSum_of_commutant X hf hs) R L hm T comm

#print axioms lemma75_of_commutant
end ClassicalFPP.SectionSeven
