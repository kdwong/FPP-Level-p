import ClassicalFPP.RestrictedConstantCoefficient
import Mathlib.RepresentationTheory.Intertwining

/-! On a twisted adjoint summand, a compact intertwiner into the twisting
line vanishes at every nonzero weight of the restricted Lie algebra. -/
noncomputable section
open Representation LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.GKCoordinates.CompactRestriction
open RationalComodule

variable {A B g K V W U : Type} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {P : GKCoordinates A g} {Q : GKCoordinates B g}
  (R : GKCoordinates.CompactRestriction P Q)
  (hd : ∀ D Z, LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact Z) =
    ⁅P.inclusion D,Z⁆)
  (p : K → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
  {τ : Representation ℂ K V} {σ : Representation ℂ K W}
  (ψ : K → ℂ) (hψ : ∀ k, ψ k ≠ 0)
  (X : U →ₗ[ℂ] g) (hX : Function.Injective X)
  (e : V ≃ₗ[ℂ] U) (b : W ≃ₗ[ℂ] ℂ)
  (he : ∀ k v, X (e (τ k v)) =
    ψ k • atPoint ((p k).comp R.coordinate.toAlgHom) P.adjoint (X (e v)))
  (hb : ∀ k w, b (σ k w) = ψ k * b w)

include hd hp hψ hX he hb in
theorem kills_restricted_weight (u : τ.IntertwiningMap σ) :
    ∃ f : Module.Dual ℂ U, (∀ v, f (e v) = b (u v)) ∧
      ∀ Y ∈ Q.inclusion.range, ∀ w (c : ℂ), ⁅Y,X w⁆ = c • X w → (c:ℂ) * f w = 0 := by
  obtain ⟨l,hl⟩ := X.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hX)
  let f := b.toLinearMap.comp (u.toLinearMap.comp e.symm.toLinearMap)
  let a := f.comp l
  have ha (w : U) : a (X w) = f w := congrArg f (LinearMap.congr_fun hl w)
  have hf (v : V) : f (e v) = b (u v) := by simp [f]
  refine ⟨f,hf,?_⟩
  intro Y hY w c hw
  have hinv (k : K) :
      a (atPoint ((p k).comp R.coordinate.toAlgHom) P.adjoint (X w)) = a (X w) := by
    obtain ⟨v,rfl⟩ := e.surjective w
    apply mul_left_cancel₀ (hψ k)
    change ψ k • a _ = ψ k * a _
    rw [← map_smul,← he,ha,ha,hf,hf,u.isIntertwining τ σ k v,hb]
  have h := R.kills_bracket hd p hp a (X w) hinv hY
  rw [hw,map_smul,ha,smul_eq_mul] at h
  exact h

end ClassicalFPP.GKCoordinates.CompactRestriction
