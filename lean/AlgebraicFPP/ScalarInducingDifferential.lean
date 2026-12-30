import ClassicalFPP.SectionSixLineInducingWeight

/-! The scalar action on an inducing line and its real Cartan weight. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (ν : Module.Dual ℂ a)


variable [TopologicalSpace K] [PreconnectedSpace K]

/-- For a one-dimensional space, an eigenfunctional determines
the action on vectors, since it is injective. -/
theorem exists_line_differential (hZ : Module.finrank ℂ Z.V = 1) :
    ∃ (η : l →ₗ⁅ℂ⁆ ℂ) (f : Module.Dual ℂ Z.V), f ≠ 0 ∧
      ∀ x v, Z.action x v = η x • v := by
  letI : FiniteDimensional ℂ Z.V := Module.finite_of_finrank_pos (by rw [hZ]; norm_num)
  obtain ⟨η, f, hf, he⟩ := line_eigenfunctional Z.action hZ
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! hall
    exact hf (LinearMap.ext hall)
  have hi : Function.Injective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hZ.trans (Module.finrank_self ℂ).symm)).mpr
    intro c
    exact ⟨(c / f w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
  refine ⟨η, f, hf, fun x v ↦ hi ?_⟩
  rw [he, map_smul, smul_eq_mul]

/-- The full inducing differential before the half-sum is subtracted. -/
def scalarInducingDifferential (η : l →ₗ⁅ℂ⁆ ℂ) : Module.Dual ℂ (p) :=
  (η.comp N.parabolicData.projection).toLinearMap +
    N.halfDensity.differential.toLinearMap + ν.comp S.projection

/-- Reality of the infinitesimal character of any initial constituent
forces reality of the same normalized Cartan weight of the coefficient. -/
theorem scalarInducingDifferential_real
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ x, Continuous fun k ↦ (κ k).ofConv x)
    (hZ : Z.IsIrreducible)
    (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (C : PositiveCartan 𝔤) (hh : C.h ≤ p)
    (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (η : l →ₗ⁅ℂ⁆ ℂ) (f : Module.Dual ℂ Z.V) (hf : f ≠ 0)
    (he : ∀ x v, Z.action x v = η x • v)
    {Y : Representations.{0} P.pairCoordinates} (hY : Y.IsIrreducible)
    (hr : C.HasRealInfinitesimalCharacter Y.action)
    (hsub : Representations.IsSubquotient Y
      ((N.parameterFunctor (S.character ν) P.preservesBracket).obj Z)) :
    (scalarInducingDifferential N S ν η).comp (LieSubalgebra.inclusion hh).toLinearMap -
      C.rho ∈ C.rootSystem.rootSpan ℝ := by
  let ι := LieSubalgebra.inclusion hh
  let lam₀ := (scalarInducingDifferential N S ν η).comp ι.toLinearMap - C.rho
  letI : Nontrivial Y.V := hY.1
  refine real_weight_of_subquotient_character C Y.action lam₀ hr
    (subquotient_character ?_ hsub)
  refine ordinary_character_of_coefficient N Z κ (S.character ν)
    hsep hc hZ hproj hspan C hh hn lam₀ f hf ?_ ?_
  · intro x v
    rw [N.parameterFibre_action, he, map_add, map_smul, map_smul, S.differential]
    simp only [lam₀, ι, scalarInducingDifferential, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LieHom.coe_toLinearMap, LieHom.comp_apply, smul_eq_mul]
    ring
  · intro x v
    have ht (ψ : (p) →ₗ⁅ℂ⁆ ℂ) : ψ (LieSubalgebra.inclusion hn x) = 0 :=
      lieCharacter_positiveRootSubalgebra_eq_zero C.h (p) C.positiveElement
        (hh C.positiveElement.property) ψ hn x
    have hη : η (N.parabolicData.projection (LieSubalgebra.inclusion hn x)) = 0 :=
      ht (η.comp N.parabolicData.projection)
    rw [N.parameterFibre_action, he, hη, ht, ht, zero_add, zero_smul, add_zero, map_zero]

end ClassicalFPP.SectionSix
