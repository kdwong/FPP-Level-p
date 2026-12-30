import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineIndex
import SharedGK.MultiplicitySpaces.MultiplicitySignatures

noncomputable section
open Representation Langlands.HarishChandra Langlands.RealCoveringGroups
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
open ABPTV RationalComodule

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {d : ℕ} {τ : Representation ℂ K (Fin d → ℂ)}
  {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {m : τ.IntertwiningMap ρ →ₗ⋆[ℂ] τ.IntertwiningMap ρ →ₗ[ℂ] ℂ}

/-- The coordinate trace in Section 9 is a strictly positive multiple of
the real part of the diagonal of any multiplicity form of Section 2.1.
The chosen coordinates of the compact type need not be orthonormal. -/
theorem traceValue_of_multiplicity [Nontrivial (Fin d → ℂ)]
    (hm : IsMultiplicityForm (toLinearMapl τ ρ) H m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f, traceValue H f = c * (m f f).re := by
  obtain ⟨p,hp,he⟩ := hm
  let e (i : Fin d) : Fin d → ℂ := Pi.single i 1
  have hne (i : Fin d) : e i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [e] at hi
  choose a ha heq using fun i ↦ hp (e i) (hne i)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (Fin d → ℂ)
  obtain ⟨i,_⟩ := Function.ne_iff.mp hxy
  refine ⟨∑ i, a i,Finset.sum_pos (fun i _ ↦ ha i) ⟨i,Finset.mem_univ i⟩,?_⟩
  intro f
  rw [traceValue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change (H (toLinearMapl τ ρ f (e j)) (toLinearMapl τ ρ f (e j))).re = _
  rw [he,heq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

end ClassicalFPP.SectionNine
