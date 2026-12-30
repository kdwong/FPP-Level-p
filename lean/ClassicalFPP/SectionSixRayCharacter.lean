import ClassicalFPP.SectionSixOrdinaryCharacter
import ClassicalFPP.SectionSixOrdinaryFrame
import ClassicalFPP.SectionFourPositiveCharacters

/-! The Cartan coefficient of a moving normalized induction. -/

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

/-- Cartan data at the initial point, for a functional on the
untwisted inducing module. The two real weights are the initial
Harish-Chandra parameter and the direction of translation. -/
structure InducingWeight (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (S : SplitData N a) (ν ξ : Module.Dual ℂ a) where
  C : PositiveCartan (ℂ ⊗[ℝ] g₀)
  hh : C.h ≤ N.parabolicData.parabolic
  hn : positiveRootSubalgebra C.h C.positiveElement ≤ N.parabolicData.parabolic
  lam : C.rootSystem.rootSpan ℝ
  real_shift : ξ.comp (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap)
    ∈ C.rootSystem.rootSpan ℝ
  f : Module.Dual ℂ Z.V
  nonzero : f ≠ 0
  weight : ∀ x : C.h, ∀ v,
    let t := LieSubalgebra.inclusion hh x
    f (Z.action (N.parabolicData.projection t) v) =
      (lam.val x + C.rho x - N.halfDensity.differential t - ν (S.projection t)) * f v
  positive : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
    f (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hn x)) v) = 0

variable [TopologicalSpace K] [PreconnectedSpace K]

/-- The same inducing coefficient yields a real infinitesimal
character at every point of the ray, including the singular points. -/
theorem InducingWeight.real_character
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ x, Continuous fun k ↦ (κ k).ofConv x)
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (d : InducingWeight N Z S ν ξ) (t : Ray)
    {J : Representations.{0} P.pairCoordinates}
    (hj : Representations.IsSubquotient J ((family) t)) :
    d.C.HasRealInfinitesimalCharacter J.action := by
  let l := ξ.comp (S.projection.comp (LieSubalgebra.inclusion d.hh).toLinearMap)
  let w : d.C.rootSystem.rootSpan ℝ :=
    ⟨d.lam.val + t.val • l, Submodule.add_mem _ d.lam.property
      (Submodule.smul_mem _ _ d.real_shift)⟩
  obtain ⟨Λ, hΛ⟩ := dominant_character_of_real_weight d.C w
  refine ⟨Λ, ?_⟩
  rw [hΛ]
  apply subquotient_character _ hj
  refine ordinary_character_of_coefficient N Z κ (splitLine N S ν ξ t.val) hsep hc hZ
    hproj hspan d.C d.hh d.hn w.val d.f d.nonzero ?_ ?_
  · intro x v
    rw [N.parameterFibre_action, map_add, map_smul, d.weight]
    simp only [splitLine, S.differential, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, w, l, LinearMap.comp_apply, LieHom.coe_toLinearMap, Complex.real_smul]
    ring
  · intro x v
    have hz (η : (p) →ₗ⁅ℂ⁆ ℂ) : η (LieSubalgebra.inclusion d.hn x) = 0 :=
      lieCharacter_positiveRootSubalgebra_eq_zero d.C.h (p) d.C.positiveElement
        (d.hh d.C.positiveElement.property) η d.hn x
    rw [N.parameterFibre_action, map_add, map_smul, d.positive, hz, hz, zero_add, zero_add,
      zero_smul]

end ClassicalFPP.SectionSix
