import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleTypes
import AlgebraicFPP.ScalarCircleRational

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle

variable {K J V : Type} [Group K] [Group J] [AddCommGroup V] [Module ℂ V]

open Representation
variable {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {q : K × ℂˣ →* J} {a : ℕ} {ρ : Representation ℂ K V}
  {σ : Representation ℂ J W} {e : V ≃ₗ[ℂ] W}
  {π : Representation ℂ K U} {τ : Representation ℂ J U}

/-- In a fixed scalar degree the same vector subspaces are stable
under the two compact actions. -/
def Above.lattice (h : Above q a π τ) (hq : Function.Surjective q) :
    Subrepresentation π ≃o Subrepresentation τ where
  toFun S := ⟨S.toSubmodule, by
    intro j u hu
    obtain ⟨⟨k,t⟩,rfl⟩ := hq j
    rw [h k t,LinearMap.smul_apply]
    exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule k hu)⟩
  invFun T := ⟨T.toSubmodule, by
    intro k u hu
    rw [← h.restrict k]
    exact T.apply_mem_toSubmodule _ hu⟩
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

/-- The finite compact multiplicities of a scalar-homogeneous
representation are retained on the determinant-one subgroup. -/
theorem Extends.finite {G : ComplexAffineGroup K} {F : ComplexAffineGroup J}
    (h : Extends q a ρ σ e) (hq : Quotient G F q)
    (hσ : F.FiniteMultiplicities σ) : G.FiniteMultiplicities ρ := by
  intro U _ _ _ π hπ hi
  by_cases ho : ∃ f : π.IntertwiningMap ρ, f ≠ 0
  · obtain ⟨f,hf⟩ := ho
    have hn : f.toLinearMap ≠ 0 := by
      intro he
      apply hf
      ext u
      exact LinearMap.congr_fun he u
    obtain ⟨τ,hτ⟩ := h.exists_type hq.onto f hn
    have hr := rational q π τ a hτ hq hπ
    have ht : IsIrreducible τ := (OrderIso.isSimpleOrder_iff (hτ.lattice hq.onto)).mp hi
    have := hσ U τ hr ht
    exact Module.Finite.equiv (h.homEquiv hq.onto hτ).symm
  push Not at ho
  exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] π.IntertwiningMap ρ)
    (fun f ↦ ⟨0,(ho f).symm⟩)

end ABPTV.ScalarCircle
end ClassicalFPP
