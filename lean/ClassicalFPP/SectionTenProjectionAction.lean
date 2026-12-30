import ClassicalFPP.SectionTenProjectionFactors

/-! Infinitesimal character of a quotient of a tensor product. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [LieRing N] [LieAlgebra ℂ N] (E : N ≃ₗ⁅ℂ⁆ (L × M))

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "mapE" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "i₁" => (Algebra.TensorProduct.includeLeft : U L →ₐ[ℂ] U L ⊗[ℂ] U M)
local notation "i₂" => (Algebra.TensorProduct.includeRight : U M →ₐ[ℂ] U L ⊗[ℂ] U M)

variable {A B H : Type*} [LieRing A] [LieAlgebra ℂ A] [LieRing B] [LieAlgebra ℂ B]
  [LieRing H] [LieAlgebra ℂ H] (F : H ≃ₗ⁅ℂ⁆ (A × B))
  (p : Z (U L) →ₐ[ℂ] U A) (q : Z (U M) →ₐ[ℂ] U B)

local notation "C₁" => centerInclusion (firstInclusion E) (first_spans E)
local notation "C₂" => centerInclusion (secondInclusion E) (second_spans E)

variable {V W T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W)
  (ρ : N →ₗ⁅ℂ⁆ Module.End ℂ T) (j : V ⊗[ℂ] W →ₗ[ℂ] T) (hs : Function.Surjective j)
  (hj : ∀ x y v w, j (π x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] σ y w) = ρ (E.symm (x,y)) (j (v ⊗ₜ[ℂ] w)))

local notation "ev" => UniversalEnvelopingAlgebra.lift ℂ

include hs hj

/-- The character of the centre of the product is determined by the
two factors. The map from the tensor product need only be surjective. -/
theorem tensor_quotient_character
    (χ : Z (U L) →ₐ[ℂ] ℂ) (ψ : Z (U M) →ₐ[ℂ] ℂ) (ω : Z (U N) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter π χ) (hψ : HasInfinitesimalCharacter σ ψ)
    (hω : ∀ x y, ω ((C₁) x * (C₂) y) = χ x * ψ y) :
    HasInfinitesimalCharacter ρ ω := by
  intro z
  induction z using center_induction E with
  | h₀ => simp
  | hadd x y hx hy =>
    intro t
    rw [Subalgebra.coe_add,map_add,LinearMap.add_apply,hx,hy,map_add,add_smul]
  | hmul x y =>
    intro t
    obtain ⟨u,rfl⟩ := hs t
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => rw [map_add,map_add,h₁,h₂,smul_add]
    | tmul v w =>
      have h₁ : ev ρ (((C₁) x).val) (j (v ⊗ₜ[ℂ] w)) = χ x • j (v ⊗ₜ[ℂ] w) := by
        let k := j.comp ((TensorProduct.mk ℂ V W).flip w)
        have hk : ∀ a v, k (π a v) = ρ (firstInclusion E a) (k v) := by
          intro a v
          change j (π a v ⊗ₜ[ℂ] w) = ρ (E.symm (a,0)) (j (v ⊗ₜ[ℂ] w))
          simpa only [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] using hj a 0 v w
        change ev ρ (inc (firstInclusion E) x.val) (k v) = χ x • k v
        rw [← intertwine_enveloping _ π ρ k hk,hχ,map_smul]
      have h₂ : ev ρ (((C₂) y).val) (j (v ⊗ₜ[ℂ] w)) = ψ y • j (v ⊗ₜ[ℂ] w) := by
        let k := j.comp (TensorProduct.mk ℂ V W v)
        have hk : ∀ a w, k (σ a w) = ρ (secondInclusion E a) (k w) := by
          intro a w
          change j (v ⊗ₜ[ℂ] σ a w) = ρ (E.symm (0,a)) (j (v ⊗ₜ[ℂ] w))
          simpa only [map_zero,LinearMap.zero_apply,TensorProduct.zero_tmul,zero_add] using hj 0 a v w
        change ev ρ (inc (secondInclusion E) y.val) (k w) = ψ y • k w
        rw [← intertwine_enveloping _ σ ρ k hk,hψ,map_smul]
      rw [Subalgebra.coe_mul,map_mul,Module.End.mul_apply,h₂,map_smul,h₁,hω,mul_smul,smul_comm]

theorem projectionFactors_character (φ₁ : A →ₗ⁅ℂ⁆ ℂ) (φ₂ : B →ₗ⁅ℂ⁆ ℂ) (φ₃ : H →ₗ⁅ℂ⁆ ℂ)
    (h₁ : ∀ x, φ₃ (firstInclusion F x) = φ₁ x)
    (h₂ : ∀ x, φ₃ (secondInclusion F x) = φ₂ x)
    (hχ : HasInfinitesimalCharacter π ((ev φ₁).comp p))
    (hψ : HasInfinitesimalCharacter σ ((ev φ₂).comp q)) :
    HasInfinitesimalCharacter ρ ((ev φ₃).comp (projectionFactors E F p q)) := by
  refine tensor_quotient_character E π σ ρ j hs hj _ _ _ hχ hψ ?_
  intro x y
  rw [AlgHom.comp_apply,projectionFactors_mul,map_mul,eval_comp _ _ _ h₁,eval_comp _ _ _ h₂]
  rfl

end ClassicalFPP.SectionTen
