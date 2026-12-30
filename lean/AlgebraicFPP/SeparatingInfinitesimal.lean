import SharedGK.Modules.Basic
import ClassicalFPP.CentralShiftPolynomial

/-! The infinitesimal character of a module separated by translates of one inducing functional. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g h n V K : Type*} [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] [LieModule.IsTrivial h h]
  [LieRing n] [LieAlgebra ℂ n] [AddCommGroup V] [Module ℂ V]
  (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (a : K → V →ₗ[ℂ] V) (f : Module.Dual ℂ V)
  (j : h →ₗ⁅ℂ⁆ g) (i : n →ₗ⁅ℂ⁆ g) (ξ₀ : Module.Dual ℂ h)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ d
local notation "Z" => Subalgebra.center ℂ (U g)

theorem cartan_functional_enveloping
    (hw : ∀ X v, f (d (j X) v) = ξ₀ X * f v) (b : U h) (v : V) :
    f (ρ (inc j b) v) = cartanEnvelopingEvaluation ξ₀ b * f v := by
  induction b using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,UniversalEnvelopingAlgebra.lift_ι_apply,
      cartanEnvelopingEvaluation_ι,hw]
  | algebraMap c =>
    rw [(inc j).commutes,(ρ).commutes,(cartanEnvelopingEvaluation ξ₀).commutes,
      Algebra.algebraMap_self_apply]
    exact f.map_smul c v
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy,add_mul]
  | mul x y hx hy => simp only [map_mul,Module.End.mul_apply,hx,hy,mul_assoc]

theorem radical_functional_enveloping
    (hn : ∀ X v, f (d (i X) v) = 0)
    (u : U g) (hu : u ∈ Submodule.span ℂ {w : U g | ∃ X : n, ∃ y : U g, w = ι₀ (i X) * y})
    (v : V) : f (ρ u v) = 0 := by
  induction hu using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨X,y,rfl⟩ := hw
    rw [map_mul,Module.End.mul_apply,UniversalEnvelopingAlgebra.lift_ι_apply,hn]
  | zero => rw [map_zero,LinearMap.zero_apply,map_zero]
  | add _ _ _ _ ha hb => rw [map_add,LinearMap.add_apply,map_add,ha,hb,zero_add]
  | smul c _ _ ha => rw [map_smul,LinearMap.smul_apply,map_smul,ha,smul_zero]

/-- The central character is evaluated on the Cartan term of an opposite
Harish-Chandra projection. The Cartan may contain a central summand. -/
theorem infinitesimal_character_of_separating_functional
    (hsep : ∀ v w, (∀ k, f (a k v) = f (a k w)) → v = w)
    (hcen : ∀ (z : Z) k v, a k (ρ z.val v) = ρ z.val (a k v))
    (hw : ∀ X v, f (d (j X) v) = ξ₀ X * f v)
    (hn : ∀ X v, f (d (i X) v) = 0)
    (χ : (Z) →ₐ[ℂ] ℂ)
    (hp : ∀ z : Z, ∃ b : U h, cartanEnvelopingEvaluation ξ₀ b = χ z ∧
      z.val - inc j b ∈ Submodule.span ℂ {u : U g | ∃ X : n, ∃ y : U g, u = ι₀ (i X) * y}) :
    HasInfinitesimalCharacter d χ := by
  intro z v
  obtain ⟨b,hb,h⟩ := hp z
  apply hsep
  intro k
  have hz := radical_functional_enveloping d f i hn _ h (a k v)
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at hz
  rw [hcen,map_smul,map_smul,smul_eq_mul,hz,cartan_functional_enveloping d f j ξ₀ hw,hb]

end ClassicalFPP.ABPTV
