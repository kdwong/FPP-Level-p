import ClassicalFPP.SectionFourPlaneIrreducible
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The actual finite highest-weight spectrum used in the real-plane exchange. -/

noncomputable section
open LieModule Module
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]

theorem highest_string_mem_lieSpan (v : U) (n : ℕ) :
    ((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v ∈
      LieSubmodule.lieSpan ℂ compactLie {v} := by
  induction n with
  | zero => simpa using LieSubmodule.subset_lieSpan (Set.mem_singleton v)
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (LieSubmodule.lieSpan ℂ compactLie {v}).lie_mem ih

def cyclicLoweringVector (v : U) (n : ℕ) : LieSubmodule.lieSpan ℂ compactLie {v} :=
  ⟨((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v, highest_string_mem_lieSpan v n⟩

theorem cyclic_weight_eigenspace_eq_span (μ : ℂ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v μ) (n : ℕ) :
    (LieModule.toEnd ℂ compactLie (LieSubmodule.lieSpan ℂ compactLie {v}) cartanH).eigenspace
      (μ - 2 * (n : ℂ)) = Submodule.span ℂ {cyclicLoweringVector v n} := by
  apply le_antisymm
  · intro w hw
    have hh := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (eigenline_in_lieSpan μ v P n w.val w.property hh)
    exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩
  · apply Submodule.span_le.mpr
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    apply Module.End.mem_eigenspace_iff.mpr
    exact Subtype.ext (P.lie_h_pow_toEnd_f n)

/-- Every weight in the finite string has multiplicity one. -/
theorem cyclic_weight_finrank_eq_one (N : ℕ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (N : ℂ)) (n : ℕ) (hn : n ≤ N) :
    Module.finrank ℂ
      ((LieModule.toEnd ℂ compactLie (LieSubmodule.lieSpan ℂ compactLie {v}) cartanH).eigenspace
        ((N : ℂ) - 2 * (n : ℂ))) = 1 := by
  rw [cyclic_weight_eigenspace_eq_span (N : ℂ) v P n]
  apply finrank_span_singleton
  intro h
  exact P.pow_toEnd_f_ne_zero_of_eq_nat rfl hn (congrArg Subtype.val h)

theorem highest_string_zero_of_gt [Module.Finite ℂ U] (N : ℕ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (N : ℂ)) (n : ℕ) (hn : N < n) :
    ((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, pow_add, Module.End.mul_apply,
    P.pow_toEnd_f_eq_zero_of_eq_nat rfl, map_zero]

/-- Every eigenvalue in a finite cyclic highest-weight submodule lies
in its finite lowering string. -/
theorem cyclic_highest_eigenvalue_bounded [Module.Finite ℂ U] (N : ℕ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (N : ℂ)) (w : U)
    (hw : w ∈ LieSubmodule.lieSpan ℂ compactLie {v}) (hw0 : w ≠ 0) (ξ : ℂ)
    (hh : ⁅cartanH, w⁆ = ξ • w) :
    ∃ n : ℕ, n ≤ N ∧ ξ = (N : ℂ) - 2 * (n : ℂ) := by
  classical
  let H := LieModule.toEnd ℂ compactLie U cartanH
  let A := {z : ℂ | ∃ n : ℕ, n ≤ N ∧ z = (N : ℂ) - 2 * (n : ℂ)}
  let R := ⨆ z ∈ A, H.eigenspace z
  have hle : (LieSubmodule.lieSpan ℂ compactLie {v}).toSubmodule ≤ R := by
    rw [← Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans (N : ℂ) v P]
    apply Submodule.span_le.mpr
    rintro z ⟨n, rfl⟩
    by_cases hn : n ≤ N
    · apply Submodule.mem_iSup_of_mem ((N : ℂ) - 2 * (n : ℂ))
      apply Submodule.mem_iSup_of_mem (show (N : ℂ) - 2 * (n : ℂ) ∈ A from ⟨n, hn, rfl⟩)
      exact Module.End.mem_eigenspace_iff.mpr (P.lie_h_pow_toEnd_f n)
    · change ((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v ∈ R
      rw [highest_string_zero_of_gt N v P n (Nat.lt_of_not_ge hn)]
      exact R.zero_mem
  by_contra hbad
  have hξ : ξ ∉ A := hbad
  have hd : Disjoint (H.eigenspace ξ) R := H.eigenspaces_iSupIndep.disjoint_biSup hξ
  exact hw0 (Submodule.disjoint_def.mp hd w (Module.End.mem_eigenspace_iff.mpr hh) (hle hw))

/-- The two weights immediately outside the finite highest-weight
interval are absent. -/
theorem cyclic_highest_outer_weights_vanish [Module.Finite ℂ U] (N : ℕ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (N : ℂ)) (w : U)
    (hw : w ∈ LieSubmodule.lieSpan ℂ compactLie {v}) (ξ : ℂ)
    (hξ : ξ = (N : ℂ) + 2 ∨ ξ = -((N : ℂ) + 2))
    (hh : ⁅cartanH, w⁆ = ξ • w) : w = 0 := by
  by_contra hw0
  obtain ⟨n, hn, he⟩ := cyclic_highest_eigenvalue_bounded N v P w hw hw0 ξ hh
  rcases hξ with rfl | rfl
  · have heZ : (N : ℤ) + 2 = (N : ℤ) - 2 * (n : ℤ) := by exact_mod_cast he
    omega
  · have heZ : -((N : ℤ) + 2) = (N : ℤ) - 2 * (n : ℤ) := by exact_mod_cast he
    omega

section Target

variable {W E : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W] [Module.Finite ℂ W]
  [AddCommGroup E] [Module ℂ E]

theorem targetSubmodule_irreducible (φ : W →ₗ[ℂ] E) (k : ℕ) (hk : k ≠ 0)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0) :
    LieModule.IsIrreducible ℂ compactLie (targetSubmodule (k : ℂ) v) := by
  apply generated_highest_irreducible (2 * (k + 1)) (targetHighest (k : ℂ) v)
  simpa using targetHighest_primitive φ (Nat.cast_ne_zero.mpr hk) v P hv

/-- The two inducing-fibre weights each occur once on the target. -/
theorem targetSubmodule_fiber_weight_dimensions (φ : W →ₗ[ℂ] E) (k : ℕ) (hk : k ≠ 0)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0) :
    Module.finrank ℂ
      (Module.End.eigenspace (R := ℂ) (M := targetSubmodule (k : ℂ) v)
        (LieModule.toEnd ℂ compactLie (targetSubmodule (k : ℂ) v) cartanH)
        (2 * (k : ℂ))) = 1 ∧
    Module.finrank ℂ
      (Module.End.eigenspace (R := ℂ) (M := targetSubmodule (k : ℂ) v)
        (LieModule.toEnd ℂ compactLie (targetSubmodule (k : ℂ) v) cartanH)
        (-(2 * (k : ℂ)))) = 1 := by
  have Q : compact_sl2.HasPrimitiveVectorWith (targetHighest (k : ℂ) v)
      ((2 * (k + 1) : ℕ) : ℂ) := by
    simpa using targetHighest_primitive φ (Nat.cast_ne_zero.mpr hk) v P hv
  have hp : ((2 * (k + 1) : ℕ) : ℂ) - 2 * ((1 : ℕ) : ℂ) = 2 * (k : ℂ) := by push_cast; ring
  have hm : ((2 * (k + 1) : ℕ) : ℂ) - 2 * ((2 * k + 1 : ℕ) : ℂ) = -(2 * (k : ℂ)) := by
    push_cast; ring
  constructor
  · rw [← hp]
    exact cyclic_weight_finrank_eq_one (2 * (k + 1))
      (targetHighest (k : ℂ) v) Q 1 (by omega)
  · rw [← hm]
    exact cyclic_weight_finrank_eq_one (2 * (k + 1))
      (targetHighest (k : ℂ) v) Q (2 * k + 1) (by omega)

/-- The plane-derived weights are absent from the actual target
submodule generated inside the tensor product. -/
theorem targetSubmodule_planeDerived_weights_vanish (φ : W →ₗ[ℂ] E) (k : ℕ) (hk : k ≠ 0)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (w : symmetricTracefree ⊗[ℂ] W) (hw : w ∈ targetSubmodule (k : ℂ) v) (ξ : ℂ)
    (hξ : ξ = 2 * ((k : ℂ) + 2) ∨ ξ = -(2 * ((k : ℂ) + 2)))
    (hh : ⁅cartanH, w⁆ = ξ • w) : w = 0 := by
  have Q : compact_sl2.HasPrimitiveVectorWith (targetHighest (k : ℂ) v)
      ((2 * (k + 1) : ℕ) : ℂ) := by
    simpa using targetHighest_primitive φ (Nat.cast_ne_zero.mpr hk) v P hv
  apply cyclic_highest_outer_weights_vanish (2 * (k + 1)) (targetHighest (k : ℂ) v) Q w hw ξ ?_ hh
  have he : ((2 * (k + 1) : ℕ) : ℂ) + 2 = 2 * ((k : ℂ) + 2) := by push_cast; ring
  simpa only [he] using hξ

end Target

end ClassicalFPP.SectionFour.RealPlane
