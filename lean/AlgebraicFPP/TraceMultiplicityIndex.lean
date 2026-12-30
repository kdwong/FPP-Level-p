import SharedGK.Modules.Basic
import AlgebraicFPP.TraceMultiplicitySign
import SharedGK.HermitianForms.DefiniteIndexBounds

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

/-- Extension by zero along an initial segment of the coordinates. -/
private theorem initial_extension {r s : ℕ} (h : r ≤ s) :
    ∃ j : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ), Function.Injective j := by
  let j : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ) :=
    { toFun := fun u i ↦ if hi : i.val < r then u ⟨i.val,hi⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases hi : i.val < r <;> simp [hi]
      map_smul' := by
        intro c x
        funext i
        by_cases hi : i.val < r <;> simp [hi] }
  refine ⟨j,fun x y hxy ↦ funext fun i ↦ ?_⟩
  simpa [j,i.isLt] using congrFun hxy (i.castLE h)

/-- The lower bound in Section 9 is exactly the corresponding inequality
for the negative index on the compact multiplicity space of Section 2.1.
The multiplicity form may be degenerate. -/
theorem negativeIndexAtLeast_iff [Nontrivial (Fin d → ℂ)]
    [FiniteDimensional ℂ (τ.IntertwiningMap ρ)]
    (hm : IsMultiplicityForm (toLinearMapl τ ρ) H m) (r : ℕ) :
    NegativeIndexAtLeast H ρ τ r ↔ r ≤ (inertia m ⊤).2 := by
  obtain ⟨c,hc,he⟩ := traceValue_of_multiplicity hm
  have he' (f : τ.IntertwiningMap ρ) :
      traceValue H f < 0 ↔ 0 < (-1 : ℝ) * (m f f).re := by
    rw [he,neg_one_mul,neg_pos]
    exact ⟨fun h ↦ neg_of_mul_neg_right h hc.le,fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  constructor
  · rintro ⟨f,hf⟩
    have hh := finrank_le_definiteIndex m ⊤ (-1) (f.codRestrict ⊤ fun _ ↦ Submodule.mem_top)
      (fun x hx ↦ (he' (f x)).mp (hf x hx))
    simpa [inertia] using hh
  · intro hr
    obtain ⟨j,hj⟩ := initial_extension hr
    obtain ⟨f,_,hf⟩ := definiteIndex_attained m ⊤ (-1)
    refine ⟨(Submodule.subtype ⊤).comp (f.comp j),fun x hx ↦ (he' _).mpr ?_⟩
    exact hf (j x) (fun heq ↦ hx (hj (heq.trans j.map_zero.symm)))

end ClassicalFPP.SectionNine
