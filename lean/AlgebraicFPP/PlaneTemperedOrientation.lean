import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTemperedBlock
import AlgebraicFPP.PlaneParitySpaces
import ClassicalFPP.SectionSevenInducedOrientation
import ClassicalFPP.SectionSevenLiftedOrientation

/-! Restriction in Lemma 7.5, first on the full product of general
linear groups and then on the subgroup of positive product determinant.
The two parts are identified by their values on that subgroup. -/

noncomputable section
open CategoryTheory Module Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Topology Classical
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneCartan
open Representations RationalComodule OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι δ : Type} [Group K]
  {A g B m : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {Q : GKCoordinates (ℂ ⊗[ℝ] A) g} [Q.Presentation]
  {M : GKCoordinates B m} [M.Presentation]
  (N : NormalizedData Q M) (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (D : (ι → ℤ) → Representations.{0} M) (blocks : ι → δ)
  (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)

variable (X₀ : Representations.{0} Q) (e₀ : X₀ ≅ (N.functor hQ).obj (D (angular l)))
local notation "KX" => ((pointRepresentation (X₀).coaction).comp κ)

variable (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (classification : ∀ d, RegularImaginary blocks d →
      QuotientAndLowest ((N.functor hQ).obj (D d)))
    (finite : FiniteDimensional ℂ ((N.functor hQ).obj (D (angular l)) ⟶ (N.functor hQ).obj (D (angular l))))
    (splitOff : ∀ {Y : Representations.{0} Q} (i : Y ⟶ (N.functor hQ).obj (D (angular l))),
      Function.Injective (linearMap i) → ∃ p : (N.functor hQ).obj (D (angular l)) ⟶ Y, i ≫ p = 𝟙 Y)
    (ha : (X₀).IsHarishChandra)

include e₀ hk hl hr classification finite splitOff ha

/-- The sign character may be the product determinant character.
In particular there is just one parity condition for the product. -/
theorem lemma75_product {ψ : K →* ℤˣ} {u : K} (R : Reflection ψ u)
    (T : Orientation ψ (KX))
    (comm : ∀ Y v, T.op ((X₀).action Y v) = (X₀).action Y (T.op v)) :
    T.Splits (X₀).action :=
  lemma75 κ hk (X₀)
    (irreducible_pullback_iso e₀
      (equal_exponent_induction N hQ D blocks l hl hr classification finite splitOff))
    ha R T comm

variable [Fintype ι] {P G E H V β : Type} [Group P] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
  {χ : G →* ℤˣ} (hχ : ∀ x, ∀ᶠ y in 𝓝 x, χ y = χ x)
  (b : Basis ((ι → ℤˣ) × β) ℂ V)
  (hc : ∀ a, ∃ t, parity t = χ (p a) ∧
    ∀ s j, σ a (b (s,j)) ∈ Orientation.sector b (s * t))
  (ht : Continuous (Orientation.parityOp b))

local notation "F" => smoothCompactFiniteSections (IG := I) p k σ
local notation "T" => Orientation.ofPlaneBasis b (χ.comp p) σ hc
local notation "Ω" => Orientation.smooth (I := I) p k σ (T) hχ ht

include hχ hc ht in
/-- The parity descriptions hold on all compact-finite sections,
including the identification of both inequivalent, nonzero summands.
The sign-reversing element in the parabolic is needed to read a section
on the positive component. -/
theorem lemma75_induced [FiniteDimensional ℝ E] (hσ : ∀ a, Continuous (σ a : V → V))
    {r : K} (R : Reflection (χ.comp k) r) (a : P) (hneg : χ (p a) = -1)
    (e : Representation.Equiv (KX) (F).toRepresentation)
    (d : g →ₗ[ℂ] ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (he : ∀ Y v, e ((X₀).action Y v) =
      smoothCompactFiniteSectionsLieAction (I := I) p k σ hσ (d Y) (e v)) :
    ((Ω).transport e).Splits (X₀).action ∧
    ∀ (ε : ℤˣ) v, v ∈ (((Ω).transport e).part (signValue ε)).toSubmodule ↔
      ∀ z : χ.ker, (e v).val.val z ∈
        ⨆ s : {s : ι → ℤˣ // parity s = ε}, Orientation.sector b s.val := by
  obtain ⟨hs, h⟩ := induced_orientation p k σ hχ (T) ht κ hk (X₀) hσ
    (irreducible_pullback_iso e₀
      (equal_exponent_induction N hQ D blocks l hl hr classification finite splitOff))
    ha R a hneg e d he
  refine ⟨hs, fun ε v ↦ ?_⟩
  rw [← Orientation.parityOp_eigenspace b ε]
  exact h (signValue ε) v

end ClassicalFPP.SectionSeven.PlaneCartan

#print axioms ClassicalFPP.SectionSeven.PlaneCartan.lemma75_product
#print axioms ClassicalFPP.SectionSeven.PlaneCartan.lemma75_induced
