import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrbitCoefficient

/-! Propagation of the positive plane tensors through induction in the stationary zero block. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open ClassicalFPP.SectionSeven.Orientation SectionFour.RealPlane HopfAlgebra
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    (N : NormalizedData P M) (F : NormalizedData Q L)

local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f
local notation "j₀" => pointPullback N.parabolicData.compact.coordinate
local notation "a₀" => pointPullback F.parabolicData.compact.coordinate
variable {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ} {ψ : WithConv (A →ₐ[ℂ] ℂ) →* ℤˣ}


namespace DiagonalStage
variable {N F} (D₀ : DiagonalStage N F φ ψ)
    (Z : Representations.{0} M) (X : Representations.{0} L)
    {W : Type} [AddCommGroup W] [Module ℂ W]

local notation "σ" => pointRepresentation Z.coaction
local notation "τ" => pointRepresentation X.coaction


variable {C l : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing l] [LieAlgebra ℂ l]
    {M₀ : GKCoordinates C l} [M₀.Presentation]
    (J : NormalizedData L M₀) (Z₀ : Representations.{0} M₀)
    (hd : EnvelopingCoaction.PreservesBracket L.adjoint)

local notation "ev₀" => J.parameterEvaluation hd (zeroTwist J) Z₀
local notation "X₀" => (J.parameterFunctor (zeroTwist J) hd).obj Z₀
local notation "c₀" => pointPullback J.parabolicData.compact.coordinate

theorem stationary_coefficient
    (e : X ⟶ (X₀)) (hi : Function.Injective (linearMap e))
    (hJ : J.MeetsCompact)
    (p : Z₀.V →ₗ[ℂ] Z.V ⊗[ℂ] W) (h₀ : Function.Injective p)
    (h₁ : ∀ c k, D₀.p ((a₀) c) = (j₀) k → D₀.R.q ((a₀) c) = 1 →
      ∃ w, (c₀) w = c ∧ ∀ v,
        p (atPoint w.ofConv Z₀.coaction v) = ((σ) k).rTensor W (p v))
    (h₂ : ∀ z, ∃ t : J.parabolicData.parabolic, t.val = D₀.v z ∧
      J.halfDensity.differential t = 0 ∧ ∀ v,
      p (Z₀.action (J.parabolicData.projection t) v) = (Z.action z).rTensor W (p v))
    (h₄ : ∀ a, ∃ b, D₀.p ((a₀) a) = (j₀) b ∧
      ∀ t, atPoint a.ofConv L.adjoint (D₀.v t) = D₀.v (atPoint b.ofConv M.adjoint t)) :
    Nonempty (D₀.Coefficient Z X) := by
  have eq (g : G D) (v) : linearMap e ((τ) g v) =
      atPoint g.ofConv (X₀).coaction (linearMap e v) :=
    (atPoint_natural g.ofConv (linearMap e) (morphism_intertwines e).2.symm v).symm
  refine D₀.orbit_coefficient Z X (p.comp ((ev₀).comp (linearMap e))) ?_ ?_ ?_ h₄
  · intro c k hh he v
    obtain ⟨w,rfl,hw⟩ := h₁ c k hh he
    simp only [LinearMap.comp_apply,eq]
    exact (congrArg p (J.parameterEvaluation_atPoint hd (zeroTwist J) Z₀ rfl w.ofConv
      (linearMap e v)).symm).trans (hw _)
  · intro z v
    obtain ⟨t,ht,hρ,hπ⟩ := h₂ z
    have hξ : (zeroTwist J).differential t = 0 := rfl
    have he : linearMap e (X.action t.val v) = (X₀).action t.val (linearMap e v) :=
      (morphism_intertwines e).1 t.val v
    rw [←ht,LinearMap.comp_apply,LinearMap.comp_apply,he,
      J.parameterEvaluation_action,hρ,hξ,zero_add,zero_smul,add_zero,hπ]
    rfl
  intro v hv
  apply hi
  rw [map_zero]
  apply J.parameterEvaluation_separating_compact_translates hd Z₀ hJ.1 (MonoidHom.id _)
    (fun s t h ↦ hL.separates s t (fun q ↦ h (WithConv.toConv q))) (zeroTwist J)
  intro k
  apply h₀
  rw [map_zero]
  have hk := hv k
  simp only [LinearMap.comp_apply,eq] at hk
  exact hk

#print axioms stationary_coefficient
end DiagonalStage
end ParityTensor
end ClassicalFPP.SectionSeven
