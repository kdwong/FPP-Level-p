import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationNormalizedForms
import ClassicalFPP.SectionThreeCompactDirection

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

/-- Covariance of the moving term follows by subtracting the actions
at parameters one and zero on the common compact picture. -/
theorem moving_covariance
    (S₀ : ClassicalFPP.Representations.{0} P) (S : Ray → ClassicalFPP.Representations.{0} P)
    (F : ∀ t, S₀.V ≃ₗ[ℂ] (S t).V)
    (hF : ∀ t, (S t).coact.comp (F t).toLinearMap =
      ((F t).toLinearMap.rTensor A).comp S₀.coact)
    (Δ : g →ₗ[ℂ] Module.End ℂ S₀.V)
    (ha : ∀ t Y v, (S t).action Y (F t v) =
      F t (S₀.action Y v + (t.val : ℂ) • Δ Y v))
    (k : K.K) (Y : g) (v : S₀.V) :
    (krep S₀.coaction) k (Δ Y v) =
      Δ ((krep P.adjoint) k Y) ((krep S₀.coaction) k v) := by
  let t : Ray := ⟨1,Set.mem_Ici.mpr zero_le_one⟩
  let p := (K.complexPoints k).ofConv
  have h (x : S₀.V) : atPoint p (S t).coaction (F t x) = F t (atPoint p S₀.coaction x) :=
    atPoint_natural p (F t).toLinearMap (hF t).symm x
  have h₁ (X : g) (x : S₀.V) :
      (S t).action X (F t x) = F t (S₀.action X x + Δ X x) := by
    simpa only [show t.val = 1 from rfl, Complex.ofReal_one, one_smul] using ha t X x
  have he := (S t).atPoint_action p Y (F t v)
  rw [h₁,h,h,h₁] at he
  have he' := (F t).injective he
  rw [map_add, S₀.atPoint_action] at he'
  exact add_left_cancel he'

/-- Reality of the coefficient after every compact translation. -/
theorem real_translated_direction
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (z : Module.Dual ℂ g) (hz : ∀ X, z (γ.lie X) = star (z X))
    (Y : g₀) (k : K.K) :
    star (z ((krep P.adjoint) k (1 ⊗ₜ[ℝ] Y))) = z ((krep P.adjoint) k (1 ⊗ₜ[ℝ] Y)) := by
  have hk : γ.coordinate.point (K.complexPoints k) = K.complexPoints k := by
    rw [hreal]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  change star (z (atPoint (K.complexPoints k).ofConv P.adjoint _)) = _
  rw [← hz, γ.adjoint, hk, hconj]
  rfl

end ClassicalFPP.SectionThree
