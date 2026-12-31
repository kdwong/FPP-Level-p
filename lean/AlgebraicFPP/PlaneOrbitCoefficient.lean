import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneJointTranslates

/-! Evaluation on a full compact orbit gives an injective tensor coefficient. -/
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

theorem orbit_coefficient
    (p : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W)
    (h₁ : ∀ c k, D₀.p ((a₀) c) = (j₀) k → D₀.R.q ((a₀) c) = 1 →
      ∀ v, p ((τ) c v) = ((σ) k).rTensor W (p v))
    (h₂ : ∀ z v, p (X.action (D₀.v z) v) = (Z.action z).rTensor W (p v))
    (h₃ : ∀ v, (∀ c, p ((τ) c v) = 0) → v = 0)
    (h₄ : ∀ a, ∃ b, D₀.p ((a₀) a) = (j₀) b ∧
      ∀ t, atPoint a.ofConv L.adjoint (D₀.v t) = D₀.v (atPoint b.ofConv M.adjoint t)) :
    Nonempty (D₀.Coefficient Z X) := by
  choose δ hδ hδ' using h₄
  obtain ⟨f,hf⟩ := joint_translates X.coaction Z.coaction (fun a : G D ↦ a.ofConv)
    (fun a ↦ ((δ a)⁻¹).ofConv) p
  have ef (a v) :
      (LinearMap.proj (R := ℂ) (φ := fun _ : G D ↦ W) a).lTensor Z.V (f v) =
        ((σ) (δ a)⁻¹).rTensor W (p ((τ) a v)) := hf a v
  refine ⟨⟨(G D) → W,f,(injective_iff_map_eq_zero f).mpr ?_,?_,?_⟩⟩
  · intro v hv
    apply h₃
    intro a
    have he := ef a v
    rw [hv,map_zero] at he
    have he' := congrArg (((σ) (δ a)).rTensor W) he
    rw [map_zero,←End.mul_apply,←LinearMap.rTensor_mul,←map_mul,mul_inv_cancel,map_one,
      show (1 : End ℂ Z.V) = LinearMap.id from rfl,LinearMap.rTensor_id,
      LinearMap.id_apply] at he'
    exact he'.symm
  · intro c k h e v
    apply function_values
    intro a
    rw [function_action,ef,ef]
    change ((σ) (δ a)⁻¹).rTensor W (p ((τ) a ((τ) c v))) =
      ((σ) k).rTensor W (((σ) (δ a)⁻¹).rTensor W (p ((τ) a v)))
    have he : D₀.p ((a₀) (a*c*a⁻¹)) = (j₀) (δ a*k*(δ a)⁻¹) := by
      simp only [map_mul,map_inv,hδ a,h]
    have he' : D₀.R.q ((a₀) (a*c*a⁻¹)) = 1 := by
      simp only [map_mul,map_inv,e,mul_one,mul_inv_cancel]
    rw [←End.mul_apply,←map_mul,←show (a*c*a⁻¹)*a=a*c by group,map_mul,End.mul_apply,
      h₁ _ _ he he',←End.mul_apply,←LinearMap.rTensor_mul,←map_mul,
      ←End.mul_apply,←LinearMap.rTensor_mul,←map_mul,
      show (δ a)⁻¹ * (δ a*k*(δ a)⁻¹) = k*(δ a)⁻¹ by group]
  intro z v
  apply function_values
  intro a
  rw [function_action,ef,ef]
  have he (x) : (τ) a (X.action (D₀.v z) x) =
      X.action (D₀.v (atPoint (δ a).ofConv M.adjoint z)) ((τ) a x) :=
    (X.atPoint_action a.ofConv _ x).trans (by rw [hδ'];rfl)
  have ee : ((σ) (δ a)⁻¹).comp (Z.action (atPoint (δ a).ofConv M.adjoint z)) =
      (Z.action z).comp ((σ) (δ a)⁻¹) := by
    ext1 w
    have hv := Z.atPoint_action (δ a).ofConv z ((σ) (δ a)⁻¹ w)
    change (σ) (δ a) _ = Z.action _ ((σ) (δ a) _) at hv
    rw [←End.mul_apply ((σ) (δ a)) ((σ) (δ a)⁻¹),←map_mul,mul_inv_cancel,map_one,End.one_apply] at hv
    rw [LinearMap.comp_apply,←hv,←End.mul_apply,←map_mul,inv_mul_cancel,map_one]
    rfl
  rw [he,h₂,←LinearMap.rTensor_comp_apply,ee,LinearMap.rTensor_comp_apply]

#print axioms orbit_coefficient
end DiagonalStage
end ParityTensor
end ClassicalFPP.SectionSeven
