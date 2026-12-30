import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixLineInducingWeight

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
  (ν ξ : Module.Dual ℂ a)


variable [TopologicalSpace K] [PreconnectedSpace K]

/-- A single extremal functional on the inducing representation and
the real infinitesimal character of the initial constituent imply the
reality of the normalized inducing weight. The representation need
not be a line. -/
theorem InducingWeight.of_initial_functional
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ x, Continuous fun k ↦ (κ k).ofConv x)
    (hZ : Z.IsIrreducible)
    (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (C : PositiveCartan 𝔤) (hh : C.h ≤ p)
    (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (hξ : ξ.comp (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap)
      ∈ C.rootSystem.rootSpan ℝ)
    (η : Module.Dual ℂ C.h) (f : Module.Dual ℂ Z.V) (hf : f ≠ 0)
    (he : ∀ x : C.h, ∀ v,
      f (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hh x)) v) = η x * f v)
    (hz : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
      f (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hn x)) v) = 0)
    {Y : Representations.{0} P.pairCoordinates} (hY : Y.IsIrreducible)
    (hr : C.HasRealInfinitesimalCharacter Y.action)
    (hsub : Representations.IsSubquotient Y ((N.parameterFunctor (S.character ν) P.preservesBracket).obj Z)) :
    Nonempty (InducingWeight N Z S ν ξ) := by
  let i := (LieSubalgebra.inclusion hh).toLinearMap
  let ξ₀ : Module.Dual ℂ C.h :=
    η + (N.halfDensity.differential.toLinearMap + ν.comp S.projection).comp i - C.rho
  have hw (x : C.h) (v : Z.V) :
      let t := LieSubalgebra.inclusion hh x
      f (Z.action (N.parabolicData.projection t) v) =
        (ξ₀ x + C.rho x - N.halfDensity.differential t - ν (S.projection t)) * f v := by
    dsimp only
    rw [he]
    simp only [ξ₀,i,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,
      LieHom.coe_toLinearMap]
    ring
  letI : Nontrivial Y.V := hY.1
  refine ⟨⟨C,hh,hn,⟨ξ₀,?_⟩,hξ,f,hf,hw,hz⟩⟩
  refine real_weight_of_subquotient_character C Y.action ξ₀ hr
    (subquotient_character ?_ hsub)
  refine ordinary_character_of_coefficient N Z κ (S.character ν)
    hsep hc hZ hproj hspan C hh hn ξ₀ f hf ?_ ?_
  · intro x v
    rw [N.parameterFibre_action,map_add,map_smul,hw]
    simp only [S.differential,LinearMap.add_apply,smul_eq_mul]
    ring
  · intro x v
    have ht (ψ : (p) →ₗ⁅ℂ⁆ ℂ) : ψ (LieSubalgebra.inclusion hn x) = 0 :=
      lieCharacter_positiveRootSubalgebra_eq_zero C.h (p) C.positiveElement
        (hh C.positiveElement.property) ψ hn x
    rw [N.parameterFibre_action,map_add,map_smul,hz,ht,ht,zero_add,zero_add,zero_smul]

end ClassicalFPP.SectionSix
