import ClassicalFPP.SectionEightDiagonalTests
import ClassicalFPP.RestrictedEigenCoefficient

/-! Area functionals for a restricted alternating-matrix representation. -/
noncomputable section
open Representation LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Areas
open RationalComodule

variable {A B g K V W : Type} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : GKCoordinates A g} {Q : GKCoordinates B g}
  {r δ : ℕ} {τ : Representation ℂ K V} {σ : Representation ℂ K W}

theorem restricted_area_bound (R : GKCoordinates.CompactRestriction P Q)
    (hd : ∀ D Z, LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact Z) =
      ⁅P.inclusion D,Z⁆)
    (p : K → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
    (ψ : K → ℂ) (hψ : ∀ k, ψ k ≠ 0)
    (X : alternating (Index r δ) →ₗ[ℂ] g) (hX : Function.Injective X)
    (e : V ≃ₗ[ℂ] alternating (Index r δ)) (b : W ≃ₗ[ℂ] ℂ)
    (he : ∀ k v, X (e (τ k v)) =
      ψ k • atPoint ((p k).comp R.coordinate.toAlgHom) P.adjoint (X (e v)))
    (hb : ∀ k w, b (σ k w) = ψ k * b w)
    (H : Fin r → g) (ht : ∀ i, H i ∈ Q.inclusion.range)
    (ε : ℂ) (hε : ε ≠ 0)
    (hw : ∀ v w : Index r δ, ∀ i, ⁅H i,X (basic v w)⁆ =
      (ε * (test i v + test i w)) • X (basic v w))
    (hδ : δ ≤ 1) (u : τ.IntertwiningMap σ) :
    ∃ y, ∀ v, b (u v) = areaDual δ y (e v) := by
  obtain ⟨f,hf,hkill⟩ := R.kills_restricted_weight hd p hp ψ hψ X hX e b he hb u
  have hzero (i : Fin r) (v w : Index r δ) : (test i v + test i w) * f (basic v w) = 0 := by
    have h := hkill (H i) (ht i) (basic v w) _ (hw v w i)
    rw [mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_left hε
  obtain ⟨y,hy,_⟩ := areaDual_of_tests hδ f hzero
  exact ⟨y,fun v ↦ (hf v).symm.trans (DFunLike.congr_fun hy (e v))⟩

end ClassicalFPP.SectionEight.Areas
