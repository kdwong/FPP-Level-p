import AlgebraicFPP.SphericalCoefficient

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)


namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair}
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule


/-- Compact Frobenius reciprocity identifies the compact restriction with
regular functions on the homogeneous space. Under this identification,
the prescribed invariant functional is evaluation at the identity. -/
theorem of_reciprocity (φ : Module.Dual ℂ X.V)
    (hφ : ∀ m ∈ M, ∀ v, φ (X.compactAction m v) = φ v)
    (h : ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W) (ψ : Module.Dual ℂ W),
      (∀ m ∈ M, ∀ w, ψ (R.action c m w) = ψ w) →
      ∃! f : W →ₗ[ℂ] X.V, (∀ k w, f (R.action c k w) = X.compactAction k (f w)) ∧
        ∀ w, φ (f w) = ψ w) :
    ∃ F : CompactInduction R M X, F.value = φ := by
  let C := (functions R M).instComodule
  obtain ⟨f,⟨hf,hv⟩,_⟩ := h C (atIdentity R M) (atIdentity_invariant (R := R) (M := M))
  let e := restrictionMap (X := X) (M := M) φ hφ
  have left : f.comp e = LinearMap.id := by
    have hx := h (Representations.coaction (P := P) (R := R) X) φ (by
      rw [Representations.action_coaction]
      exact hφ)
    apply hx.unique
    · constructor
      · rw [Representations.action_coaction]
        intro k v
        change f (restrictionMap (X := X) φ hφ (X.compactAction k v)) = _
        rw [restrictionMap_action]
        exact hf k _
      · intro v
        exact (hv (e v)).trans (restrictionMap_identity (X := X) φ hφ v)
    · rw [Representations.action_coaction]
      exact ⟨fun _ _ ↦ rfl,fun _ ↦ rfl⟩
  have right : e.comp f = LinearMap.id := by
    ext1 y
    apply functions_ext
    intro k
    change R.point k (restrictionMap (X := X) φ hφ (f y)).val = R.point k y.val
    rw [restrictionMap_at,← hf,hv]
    exact atIdentity_translate k y
  let equiv : X.V ≃ₗ[ℂ] leftInvariantFunctions R M :=
    LinearEquiv.ofLinear e f right left
  have hr : ∀ (k g : R.K) x, R.point k (equiv (X.compactAction g x)).val =
      R.point (k * g) (equiv x).val := by
    intro k g x
    change R.point k (e (X.compactAction g x)).val = R.point (k * g) (e x).val
    dsimp only [e]
    rw [restrictionMap_action,translation]
  refine ⟨⟨equiv,hr⟩, ?_⟩
  ext1 v
  exact restrictionMap_identity (X := X) φ hφ v

end CompactInduction
end SectionNine
end ClassicalFPP
