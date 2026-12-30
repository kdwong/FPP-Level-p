import ClassicalFPP.CentralFactorEvaluation
import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import TauCeti.Algebra.Coalgebra.Comodule.Hom
import ClassicalFPP.ProductLieComparison

/-! Infinitesimal characters on direct factors. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "mapU" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ

/-- The target is the sum of the image of $f$ and its Lie centralizer. -/
def SpansWithCentralizer (f : L →ₗ⁅ℂ⁆ M) : Prop :=
  ∀ y : M, ∃ x : L, ∀ a : L, ⁅y - f x, f a⁆ = 0

variable (f : L →ₗ⁅ℂ⁆ M) (hf : SpansWithCentralizer f)

theorem map_commute {y : M} (hy : ∀ a : L, ⁅y,f a⁆ = 0) (u : U L) :
    Commute (ι y) (mapU f u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» a =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    have he := congrArg (ι) (hy a)
    rw [LieHom.map_lie,map_zero] at he
    exact sub_eq_zero.mp he
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes c _).symm
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb

/-- The inclusion of a direct factor acts on enveloping centres. -/
def centerInclusion (hf : SpansWithCentralizer f) : Z (U L) →ₐ[ℂ] Z (U M) := by
  refine ((mapU f).comp (Z (U L)).val).codRestrict (Z (U M)) fun z ↦ ?_
  apply Subalgebra.mem_center_iff.mpr
  intro u
  change Commute u (mapU f z.val)
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» y =>
    obtain ⟨x,hx⟩ := hf y
    have hz : Commute (ι x) z.val := Subalgebra.mem_center_iff.mp z.property _
    have h := (map_commute f hx z.val).add_left (hz.map (mapU f))
    rwa [TauCeti.UniversalEnvelopingAlgebra.map_ι,← map_add,sub_add_cancel] at h
  | algebraMap c => exact Algebra.commutes c _
  | add a b ha hb => exact ha.add_left hb
  | mul a b ha hb => exact ha.mul_left hb

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W)

theorem intertwine_enveloping (j : V →ₗ[ℂ] W)
    (hj : ∀ x v, j (π x v) = σ (f x) (j v)) (u : U L) (v : V) :
    j (ρ π u v) = ρ σ (mapU f u) (j v) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply,hj]
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,map_one,LinearMap.smul_apply,
      Module.End.one_apply]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | mul a b ha hb => simp only [map_mul,Module.End.mul_apply,ha,hb]

/-- Restrict the infinitesimal character along an injective intertwiner.
Surjectivity of the intertwiner is unnecessary. -/
theorem character_of_embedding (χ : Z (U M) →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter σ χ)
    (j : V →ₗ[ℂ] W) (hi : Function.Injective j)
    (hj : ∀ x v, j (π x v) = σ (f x) (j v)) :
    HasInfinitesimalCharacter π (χ.comp (centerInclusion f hf)) := by
  intro z v
  apply hi
  rw [map_smul,intertwine_enveloping f π σ j hj]
  exact hχ (centerInclusion f hf z) (j v)

variable {N : Type*} [LieRing N] [LieAlgebra ℂ N] (e : N ≃ₗ⁅ℂ⁆ (L × M))

abbrev firstInclusion := e.symm.toLieHom.comp (LieHom.inl ℂ L M)
abbrev secondInclusion := e.symm.toLieHom.comp (LieHom.inr ℂ L M)

theorem first_spans : SpansWithCentralizer (firstInclusion e) := by
  intro y
  refine ⟨(e y).1,fun a ↦ e.injective ?_⟩
  rw [LieHom.map_lie,map_sub,map_zero]
  apply Prod.ext
  <;> simp [firstInclusion]

theorem second_spans : SpansWithCentralizer (secondInclusion e) := by
  intro y
  refine ⟨(e y).2,fun a ↦ e.injective ?_⟩
  rw [LieHom.map_lie,map_sub,map_zero]
  apply Prod.ext
  <;> simp [secondInclusion]

end ClassicalFPP.SectionTen
