import SharedGK.Modules.Basic
import ClassicalFPP.EnvelopingAdjunction

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The universal property with the conjugate complex scalar structure on the target. -/
private theorem conjugate_lift_aux {B : Type*} [Ring B] (a : ℂ →+* B)
    (ha : ∀ z b, a z * b = b * a z) (f : g → B)
    (hf : ∀ X Y, f (X + Y) = f X + f Y) (hs : ∀ z : ℂ, ∀ X, f (z • X) = a z * f X)
    (hb : ∀ X Y, f ⁅X,Y⁆ = f X * f Y - f Y * f X) :
    ∃ F : U g →+* B, (∀ X, F (ι₀ X) = f X) ∧
      ∀ z, F (algebraMap ℂ (U g) z) = a z := by
  let : Algebra ℂ B := a.toAlgebra' ha
  let d : g →ₗ⁅ℂ⁆ B := { toFun := f, map_add' := hf, map_smul' := hs, map_lie' := by exact hb _ _ }
  let F := UniversalEnvelopingAlgebra.lift ℂ d
  exact ⟨F.toRingHom,fun X ↦ UniversalEnvelopingAlgebra.lift_ι_apply ℂ d X,F.commutes⟩

/-- The multiplicative conjugation on the enveloping algebra induced by an
antilinear Lie involution. The last assertion preserves the full centre. -/
theorem exists_enveloping_conjugation (c : g →ₗ⋆[ℂ] g)
    (hb : ∀ X Y, c ⁅X,Y⁆ = ⁅c X,c Y⁆) (hc : Function.Involutive c) :
    ∃ F : U g →+* U g, (∀ X, F (ι₀ X) = ι₀ (c X)) ∧
      (∀ z, F (algebraMap ℂ (U g) z) = algebraMap ℂ (U g) (star z)) ∧
      Function.Involutive F ∧
      ∀ z : Subalgebra.center ℂ (U g), F z.val ∈ Subalgebra.center ℂ (U g) := by
  obtain ⟨F,hf,hs⟩ := conjugate_lift_aux
    ((algebraMap ℂ (U g)).comp (starRingEnd ℂ))
    (fun z b ↦ Algebra.commutes (star z) b) (fun X ↦ ι₀ (c X))
    (fun X Y ↦ by rw [map_add,map_add])
    (fun z X ↦ by rw [map_smulₛₗ,map_smul,Algebra.smul_def]; rfl)
    (fun X Y ↦ by rw [hb,LieHom.map_lie]; rfl)
  change ∀ z, F (algebraMap ℂ (U g) z) = algebraMap ℂ (U g) (star z) at hs
  have hi : Function.Involutive F := by
    intro u
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» X => rw [hf,hf,hc X]
    | algebraMap z => rw [hs,hs,star_star]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  refine ⟨F,hf,hs,hi,fun z ↦ ?_⟩
  rw [Subalgebra.mem_center_iff]
  intro u
  obtain ⟨x,rfl⟩ := hi.surjective u
  rw [← map_mul,← map_mul,(Subalgebra.mem_center_iff.mp z.property x)]

end ClassicalFPP.SectionNine
