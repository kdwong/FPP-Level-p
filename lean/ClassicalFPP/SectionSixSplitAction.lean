import ClassicalFPP.SectionSixOrdinaryFrame
import ClassicalFPP.CompactLieHermitianConjugation

/-! Compact induction on the split line of a fixed Levi. -/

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
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (ν ξ : Module.Dual ℂ a)

local notation "family" => ordinaryRay N Z (splitLine N S ν ξ)

/-- Extension of the direction of the split parameter, with its real
structure, and compact realization of the original inductions. -/
theorem split_compact_action (hP : P.AdjointDefinedOverReal)
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hreal : ∀ x : p, ∃ y : p, y.val = complexificationConjugation g₀ x.val ∧
      ξ (S.projection y) = conj (ξ (S.projection x))) :
    ∃ C : CompactAction κ (P.pairCoordinatesConjugation hP) (family),
      (∀ x : p, C.ζ x.val = ξ (S.projection x)) ∧ (∀ x : P.k, C.ζ x.val = 0) ∧
      ∃ F : C.F ≃ₗ[ℂ] Z.V, ∀ (t : Ray) (x : ((family) o).V),
        F (C.ev x) = N.parameterEvaluation P.preservesBracket
          (splitLine N S ν ξ t.val) Z (C.E t x) := by
  have hr : P.pairCoordinates.inclusion.range = P.k := P.range_eq_fixed
  obtain ⟨ζ, ⟨hp, hk⟩, _⟩ := N.exists_splitDifferentialExtension S ξ
    (by rw [hr]; exact hspan) (fun x hx ↦ hinter x (hr ▸ hx))
  have hk' (x : P.k) : ζ x.val = 0 := by
    obtain ⟨y, hy⟩ := (show x.val ∈ P.pairCoordinates.inclusion.range by rw [hr]; exact x.property)
    exact (congrArg ζ hy.symm).trans (hk y)
  have hζ (x : 𝔤) : ζ (complexificationConjugation g₀ x) = conj (ζ x) := by
    have hx : x ∈ (p).toSubmodule ⊔ P.k.toSubmodule := by rw [hspan]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w, hw, he⟩ := hreal ⟨y, hy⟩
    have h₁ : ζ (complexificationConjugation g₀ y) = conj (ζ y) := by
      change w.val = complexificationConjugation g₀ y at hw
      rw [← hw, hp w, he, ← hp ⟨y, hy⟩]
    have h₂ : ζ (complexificationConjugation g₀ z) = 0 :=
      hk' (P.compactLieConjugation ⟨z, hz⟩)
    rw [map_add, map_add, map_add, map_add, h₁, h₂, show ζ z = 0 from hk' ⟨z, hz⟩, map_zero]
  obtain ⟨C, hc, hF⟩ := ordinary_compact_action N Z κ hP hκ hspan hinter
    (splitLine N S ν ξ) (fun t ↦ S.compact_trivial _) ζ hζ hk' (by
      intro t x
      simp only [splitLine, S.differential, hp, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, zero_mul, add_zero, add_sub_cancel_left])
  exact ⟨C, hc.symm ▸ hp, hc.symm ▸ hk', hF⟩

end ClassicalFPP.SectionSix
