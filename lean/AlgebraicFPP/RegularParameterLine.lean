import SharedGK.Modules.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Data.Set.Countable

/-! Simultaneous avoidance of exceptional affine hyperplanes on a complex line. -/

noncomputable section

namespace ClassicalFPP

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Finite ι]

/-- A finite family of nonzero linear forms may each have countably
many exceptional values. Through every parameter there is a complex
affine family on which all but countably many parameters avoid these values. -/
theorem exists_line_countable_exceptional
    (L : ι → Module.Dual ℂ E) (hn : ∀ i, L i ≠ 0)
    (B : ι → Set ℂ) (hb : ∀ i, (B i).Countable) (ν : E) :
    ∃ z : E, (∀ i, L i z ≠ 0) ∧
      Set.Countable {t : ℂ | ∃ i, L i (ν + t • z) ∈ B i} := by
  have h (i : ι) : ∃ x, L i x ≠ 0 := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (hn i)
    exact ⟨x, hx⟩
  obtain ⟨z, hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists L h
  let f (i : ι) (t : ℂ) := L i (ν + t • z)
  have hi (i : ι) : Function.Injective (f i) := by
    intro a b hab
    simp only [f, map_add, map_smul, smul_eq_mul, add_right_inj] at hab
    exact mul_right_cancel₀ (hz i) hab
  refine ⟨z, hz, ?_⟩
  have hc : (⋃ i, (f i) ⁻¹' B i).Countable :=
    Set.countable_iUnion fun i ↦ (hb i).preimage (hi i)
  apply hc.mono
  rintro t ⟨i, ht⟩
  exact Set.mem_iUnion.mpr ⟨i, ht⟩

/-- A comparison valid off these hyperplanes is valid at infinitely
many points on a line through any parameter, including a singular one. -/
theorem exists_line_infinite_regular
    (L : ι → Module.Dual ℂ E) (hn : ∀ i, L i ≠ 0)
    (B : ι → Set ℂ) (hb : ∀ i, (B i).Countable) (ν : E)
    (R : E → Prop) (hr : ∀ μ, (∀ i, L i μ ∉ B i) → R μ) :
    ∃ z : E, Set.Infinite {t : ℂ | R (ν + t • z)} := by
  obtain ⟨z, _, hz⟩ := exists_line_countable_exceptional L hn B hb ν
  refine ⟨z, fun hfin ↦ not_countable_complex ?_⟩
  apply (hz.union hfin.countable).mono
  intro t _
  by_cases ht : ∃ i, L i (ν + t • z) ∈ B i
  · exact Or.inl ht
  · exact Or.inr (hr _ (fun i hi ↦ ht ⟨i, hi⟩))

end ClassicalFPP
