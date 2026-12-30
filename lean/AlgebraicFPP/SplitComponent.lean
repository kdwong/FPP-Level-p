import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryDeformation
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

open OrdinaryInduction
variable {B₀ l a : Type} [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B₀ l} [L.Presentation]
    (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : ClassicalFPP.Representations.{0} L)
    [AddCommGroup a] [Module ℂ a]
    (D₀ : OrdinaryInduction.SplitData T a) (ν₀ ξ : Module.Dual ℂ a)
    (hspan : T.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : T.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)

local notation "par" => T.parabolicData.parabolic

include hspan in
/-- A linear choice of the parabolic and compact terms. -/
theorem compact_parabolic_terms :
    ∃ (X : g →ₗ[ℂ] (par)) (D : g →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ A),
      ∀ Y, Y = (X Y).val - P.inclusion (D Y) := by
  let F := (par).incl.toLinearMap.coprod P.inclusion.toLinearMap
  have hF : F.range = ⊤ := by
    change LinearMap.range ((par).toSubmodule.subtype.coprod P.inclusion.toLinearMap) = ⊤
    rw [LinearMap.range_coprod, Submodule.range_subtype]
    exact hspan
  obtain ⟨G,hG⟩ := F.exists_rightInverse_of_surjective hF
  refine ⟨(LinearMap.fst ℂ _ _).comp G, -((LinearMap.snd ℂ _ _).comp G), fun Y ↦ ?_⟩
  change Y = (G Y).1.val - P.inclusion (-(G Y).2)
  rw [map_neg, sub_neg_eq_add]
  exact (LinearMap.congr_fun hG Y).symm

include hspan hi in
/-- The split projection is independent of the decomposition used in
the compact picture, even if the parabolic meets the compact algebra
in a nonzero subalgebra. -/
theorem splitComponent_eq (Y : g) (X X' : par)
    (D D' : AlgebraicGroupLieAlgebra ℂ A)
    (h : Y = X.val - P.inclusion D) (h' : Y = X'.val - P.inclusion D') :
    D₀.projection X = D₀.projection X' := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun z ↦ ?_
  obtain ⟨hp,hk⟩ := splitMotion_spec T D₀ z hspan hi
  have he := congrArg (splitMotion T D₀ z hspan hi) (h.symm.trans h')
  rw [map_sub, map_sub, hp, hp, hk, hk, sub_zero, sub_zero] at he
  rw [map_sub, he, sub_self]

include hspan hi in
theorem existsUnique_splitComponent :
    ∃! q : g →ₗ[ℂ] a, ∀ Y, ∃ X : par,
      (∃ d, Y = X.val - P.inclusion d) ∧ D₀.projection X = q Y := by
  obtain ⟨X,D,h⟩ := compact_parabolic_terms T hspan
  refine ⟨D₀.projection.comp X,fun Y ↦ ⟨X Y,⟨D Y,h Y⟩,rfl⟩,?_⟩
  intro q hq
  apply LinearMap.ext
  intro Y
  obtain ⟨X',⟨D',h'⟩,he⟩ := hq Y
  exact he.symm.trans (splitComponent_eq T D₀ hspan hi Y X' (X Y) D' (D Y) h' (h Y))

/-- The split component used in the map Φ in (D4). -/
def splitComponent : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] a :=
  (existsUnique_splitComponent T D₀ hspan hi).exists.choose

theorem splitComponent_spec (Y : g) :
    ∃ X : par, (∃ d, Y = X.val - P.inclusion d) ∧
      D₀.projection X = splitComponent T D₀ hspan hi Y :=
  (existsUnique_splitComponent T D₀ hspan hi).exists.choose_spec Y

end ClassicalFPP.SectionThree
