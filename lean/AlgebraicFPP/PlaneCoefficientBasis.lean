import SharedGK.Modules.Basic

/-! Joint eigenvectors and their coordinate functionals. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace SectionNine

/-- If a basis consists of eigenvectors for a family of endomorphisms,
its coordinate functionals have the same eigenvalues for the transposed
endomorphisms. The coordinates separate all vectors, even in infinite dimension. -/
theorem joint_coordinate_maps {H S T V : Type} [AddCommGroup V] [Module ℂ V]
    (e : Module.Basis (S × T) ℂ V) (ρ : H → Module.End ℂ V) (d : H → S → T → ℂ)
    (hd : ∀ h s t, ρ h (e (s,t)) = d h s t • e (s,t)) :
    ∃ Φ : V →ₗ[ℂ] S → T → ℂ, Function.Injective Φ ∧
      ∀ h v s t, Φ (ρ h v) s t = d h s t * Φ v s t := by
  classical
  let Φ := LinearMap.pi (fun s : S ↦ LinearMap.pi (fun t : T ↦ e.coord (s,t)))
  refine ⟨Φ,?_,?_⟩
  · intro x y h
    apply e.repr.injective
    apply Finsupp.ext
    rintro ⟨s,t⟩
    exact congrFun (congrFun h s) t
  · intro h v s t
    have hu : (e.coord (s,t)).comp (ρ h) = d h s t • e.coord (s,t) := by
      apply e.ext
      rintro ⟨a,b⟩
      rw [LinearMap.comp_apply,hd,map_smul,LinearMap.smul_apply]
      by_cases hx : (a,b) = (s,t)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
        rfl
      · simp only [Module.Basis.coord_apply,e.repr_self,Finsupp.single_apply,
          if_neg hx,smul_zero]
    exact LinearMap.congr_fun hu v

end SectionNine
end ClassicalFPP
