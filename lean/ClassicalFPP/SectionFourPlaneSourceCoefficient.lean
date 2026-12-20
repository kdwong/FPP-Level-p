import ClassicalFPP.SectionFourPlaneWeights
import Mathlib.LinearAlgebra.Basis.Basic

/-! The highest-weight coefficient in the original finite compact representation. -/

noncomputable section
open LieModule Module

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  [LieModule.IsIrreducible ℂ compactLie U]

/-- The lowering string of a primitive vector of integral highest weight
is a basis of the original irreducible compact module. -/
theorem exists_compactHighestStringBasis (N : ℕ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (N : ℂ)) :
    ∃ b : Basis (Fin (N + 1)) ℂ U,
      ∀ n, b n = ((LieModule.toEnd ℂ compactLie U loweringF) ^ (n : ℕ)) v := by
  let f := LieModule.toEnd ℂ compactLie U loweringF
  let H := LieModule.toEnd ℂ compactLie U cartanH
  let w (n : Fin (N + 1)) := (f ^ (n : ℕ)) v
  have hμ : Function.Injective (fun n : Fin (N + 1) ↦ (N : ℂ) - 2 * ((n : ℕ) : ℂ)) := by
    intro n m hnm
    apply Fin.ext
    have he : ((n : ℕ) : ℂ) = ((m : ℕ) : ℂ) := by linear_combination -(1 / 2 : ℂ) * hnm
    exact_mod_cast he
  have hLI : LinearIndependent ℂ w := H.eigenvectors_linearIndependent' _ hμ w (by
    intro n
    exact Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (P.lie_h_pow_toEnd_f n),
        P.pow_toEnd_f_ne_zero_of_eq_nat rfl (by omega)⟩)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    rw [← Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (N : ℂ) v P]
    apply Submodule.span_le.mpr
    rintro z ⟨n, rfl⟩
    by_cases hn : n ≤ N
    · exact Submodule.subset_span ⟨⟨n, by omega⟩, rfl⟩
    · change ((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v ∈ _
      rw [highest_string_zero_of_gt N v P n (by omega)]
      exact Submodule.zero_mem _
  exact ⟨Basis.mk hLI hspan, fun n ↦ Basis.mk_apply hLI hspan n⟩

/-- A normalized highest-weight functional vanishes at every lower
position of the original finite string and intertwines the Cartan action
with the highest-weight character. -/
theorem exists_compactHighestCoefficient (N : ℕ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (N : ℂ)) :
    ∃ χ : U →ₗ[ℂ] ℂ,
      χ v = 1 ∧
      (∀ n : ℕ, 0 < n → χ (((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v) = 0) ∧
      (∀ u : U, χ ⁅cartanH, u⁆ = (N : ℂ) * χ u) := by
  classical
  obtain ⟨b, hb⟩ := exists_compactHighestStringBasis N v P
  let i₀ : Fin (N + 1) := ⟨0, by omega⟩
  let χ : U →ₗ[ℂ] ℂ := b.coord i₀
  have hχ (n : Fin (N + 1)) : χ (b n) = if i₀ = n then 1 else 0 := by
    simp [χ, Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hv : b i₀ = v := by simpa [i₀] using hb i₀
  refine ⟨χ, ?_, ?_, ?_⟩
  · rw [← hv, hχ]
    simp
  · intro n hn
    by_cases hnN : n ≤ N
    · let i : Fin (N + 1) := ⟨n, by omega⟩
      have hi : i₀ ≠ i := by intro he; have := congrArg Fin.val he; dsimp [i₀, i] at this; omega
      rw [← hb i, hχ, if_neg hi]
    · rw [highest_string_zero_of_gt N v P n (by omega), map_zero]
  · have he : χ.comp (LieModule.toEnd ℂ compactLie U cartanH) = (N : ℂ) • χ := by
      apply b.ext
      intro n
      change χ ⁅cartanH, b n⁆ = (N : ℂ) • χ (b n)
      rw [hb, P.lie_h_pow_toEnd_f, map_smul, ← hb, hχ]
      split_ifs with hn
      · subst n
        simp [i₀]
      · simp
    intro u
    exact LinearMap.congr_fun he u

end ClassicalFPP.SectionFour.RealPlane
