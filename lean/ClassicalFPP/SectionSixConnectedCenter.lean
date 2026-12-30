import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalTangent
import ClassicalFPP.SectionFourZuckermanCentralAction
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import ClassicalFPP.SectionSixOrdinaryAction

/-! The enveloping centre for a connected family of compact real points. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open TauCeti.Comodule OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀

variable [TopologicalSpace K] [PreconnectedSpace K]
  (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (hc : ∀ x, Continuous fun k ↦ (κ k).ofConv x)

include hsep hc in
/-- A separating connected family of points excludes nontrivial
idempotents in the complex coordinate algebra. -/
theorem connected_coordinates (x : ℂ ⊗[ℝ] A) (hx : x * x = x) : x = 0 ∨ x = 1 := by
  let f := fun k ↦ (κ k).ofConv x
  have hv (k) : f k = 0 ∨ f k = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp ((map_mul (κ k).ofConv x x).symm.trans
      (congrArg (κ k).ofConv hx))
  have hf : (Set.range f).Finite := by
    refine ((Set.finite_singleton (1 : ℂ)).insert 0).subset ?_
    rintro _ ⟨k, rfl⟩
    exact hv k
  have h : (Set.range f).Subsingleton :=
    (isPreconnected_range (hc x)).isDiscrete_iff_subsingleton.mp hf.isDiscrete
  have he (k) : f k = f 1 := h (Set.mem_range_self k) (Set.mem_range_self 1)
  rcases hv 1 with h₀ | h₁
  · exact Or.inl (hsep _ _ fun k ↦ (he k).trans (h₀.trans (map_zero _).symm))
  · exact Or.inr (hsep _ _ fun k ↦ (he k).trans (h₁.trans (map_one _).symm))

include hsep hc in
/-- The compact adjoint action fixes the full enveloping centre.
Its differential is the commutator with the included compact element. -/
theorem connected_center_fixed (P : CartanPair A g₀) [P.pairCoordinates.Presentation]
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)) :
    (EnvelopingCoaction.comodule P.adjoint P.preservesBracket).coact z.val =
      z.val ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A) := by
  let := EnvelopingCoaction.comodule P.adjoint P.preservesBracket
  let : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) ℂ := TauCeti.Comodule.trivial
  let f := LinearMap.toSpanSingleton ℂ _ z.val
  have hf : f 1 = z.val := one_smul ℂ z.val
  have ha : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := fun x y h ↦ hsep x y fun _ ↦ h _
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have h := colinear_of_lieIntertwining_of_connected ha (connected_coordinates κ hsep hc) f
    (by
      intro D c
      have h₀ : lieAction (B := ℂ ⊗[ℝ] A) ℂ D c = 0 := by
        change LinearMap.tensorComponent (tangentFunctional _ D) (c ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A)) = 0
        rw [LinearMap.tensorComponent_tmul]
        have he : tangentFunctional _ D 1 = 0 := by
          change Coalgebra.counit (D.val 1) = (0 : ℂ)
          simp
        rw [he, zero_smul]
      have he := EnvelopingCoaction.differential_adjoint P.adjoint P.preservesBracket
        D (P.inclusion D) (P.adjoint_differential D) z.val
      rw [Subalgebra.mem_center_iff.mp z.property (ι ℂ (P.inclusion D)), sub_self] at he
      rw [h₀, map_zero]
      change 0 = (lieAction (B := ℂ ⊗[ℝ] A) _ D) (c • z.val)
      rw [map_smul]
      exact (smul_zero c).symm.trans (congrArg (c • ·) he.symm))
  have he := LinearMap.congr_fun h (1 : ℂ)
  change f.rTensor (ℂ ⊗[ℝ] A) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A)) = coact (R := ℂ) (C := ℂ ⊗[ℝ] A) (f 1) at he
  rw [LinearMap.rTensor_tmul, hf] at he
  exact he.symm

end ClassicalFPP.SectionSix
