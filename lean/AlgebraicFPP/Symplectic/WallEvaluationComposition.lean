import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialRelativeWallPair

/-! The same normalized restriction after composition with an inducing evaluation. -/
noncomputable section

open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups Representation WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

private theorem compose_restriction_evaluation
    {X Y Z V G : Type} [Monoid G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G X} {σ : Representation ℂ G Y}
    {E : Y →ₗ[ℂ] Z} {F : X →ₗ[ℂ] Z} {P : Representation.IntertwiningMap ρ σ → Prop}
    (e : Z →ₗ[ℂ] V)
    (h : ∃ t : Representation.IntertwiningMap ρ σ, E.comp t.toLinearMap = F ∧ P t) :
    ∃ t : Representation.IntertwiningMap ρ σ, (e.comp E).comp t.toLinearMap = e.comp F ∧ P t := by
  obtain ⟨t, ht, hp⟩ := h
  exact ⟨t, congrArg (LinearMap.comp e) ht, hp⟩

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K" => originalSymplecticCartanPair n
local notation "I" => Fin n ⊕ Fin n
local notation:max "wt" x:arg => OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation:max "B" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation:max "P₀" x:arg => lemma47SplitAmbientPair x
local notation:max "P" x:arg => lemma47SplitParabolicPair x
local notation:max "L" x:arg => lemma47SplitLeviPair x

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private local instance (a : Fin n → ℝ) : Module.Flat ℂ (B a) :=
  @Module.Flat.of_free ℂ (B a) _ _ _ (Module.Free.of_divisionRing ℂ (B a))

variable (x y : Fin n → ℝ) (φ : (B y) →ₐc[ℂ] (B x))
  (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (B x))
  (hxy : ∀ i j : Fin n ⊕ Fin n, wt y i < wt y j → wt x i < wt x j)

local notation "D" => (p x).comap (l y).incl
local notation "wallIncl" => (l y).incl

local notation "inc" => lemma47SplitWallParabolicInclusion x y
local notation "Pᵣ" => lemma47SplitWallParabolicPair x y φ hφ hBx

local notation "Std" => lemma47SplitNormalizedData x
local notation "RelStd" => lemma47SplitWallNormalizedData x y φ hφ hBx hxy

abbrev lemma47SplitWall_exists_composed_pointMap
    (χ : PairCharacter (P x)) (hχ : (χ.value : B x) = 1)
    (Z : Representations.{0} (L x)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : Z.V →ₗ[ℂ] V) :=
  compose_restriction_evaluation e
    (lemma47SplitWall_exists_standardRestriction_pointMap x y φ hφ hBx hxy χ hχ Z)

end ClassicalFPP.SectionFour
