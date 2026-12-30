import SharedGK.Modules.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]

/-- Nakayama's lemma gives a regular function equal to one at the
given point and zero at all other points of the indicated closed
subscheme. No smoothness hypothesis is required. -/
theorem isolated_point (ε : B →ₐ[ℂ] ℂ) (I : Ideal B)
    (h : RingHom.ker ε ≤ I ⊔ RingHom.ker ε * RingHom.ker ε) :
    ∃ b : B, ε b = 1 ∧ ∀ p : B →ₐ[ℂ] ℂ, I ≤ RingHom.ker p → p ≠ ε → p b = 0 := by
  letI := Algebra.FiniteType.isNoetherianRing ℂ B
  let m := RingHom.ker ε
  let N := Submodule.map I.mkQ m
  have he : Submodule.map I.mkQ I = ⊥ :=
    by
      rw [← le_bot_iff]
      rintro _ ⟨x,hx,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero I).mpr hx
  have hn : N ≤ m • N := by
    have h₁ : m ≤ I ⊔ m • (m : Submodule B B) := h
    have h₂ := Submodule.map_mono (f := I.mkQ) h₁
    rwa [Submodule.map_sup,he,bot_sup_eq,Submodule.map_smul''] at h₂
  have hfg : N.FG := (IsNoetherian.noetherian m).map I.mkQ
  obtain ⟨b,hb,hb'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m N hfg hn
  have hb₁ : ε (b - 1) = 0 := hb
  rw [map_sub,map_one,sub_eq_zero] at hb₁
  refine ⟨b,hb₁,fun p hp hne ↦ ?_⟩
  by_contra h₀
  apply hne
  apply AlgHom.ext
  intro y
  let z := y - algebraMap ℂ B (ε y)
  have hz : z ∈ m := by
    change ε (y - algebraMap ℂ B (ε y)) = 0
    rw [map_sub,ε.commutes,Algebra.algebraMap_self_apply,sub_self]
  have he' : I.mkQ (b * z) = 0 := by
    change I.mkQ (b • z) = 0
    rw [map_smul]
    exact hb' _ (Submodule.mem_map_of_mem hz)
  have hz' : p (b * z) = 0 := hp ((Submodule.Quotient.mk_eq_zero I).mp he')
  rw [map_mul,mul_eq_zero] at hz'
  have hp' := hz'.resolve_left h₀
  simpa only [z,map_sub,p.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] using hp'

end CompactQuotient
end ABPTV
end ClassicalFPP
