import ClassicalFPP.SectionFourPlaneDetection
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Irreducibility of the actual highest-weight component in the real-plane exchange. -/

noncomputable section
open LieModule Module

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]

/-- Every eigenspace in a cyclic highest-weight submodule is spanned by
the corresponding lowering vector. -/
theorem eigenline_in_lieSpan (μ : ℂ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v μ) (n : ℕ) (w : U)
    (hw : w ∈ LieSubmodule.lieSpan ℂ compactLie {v})
    (hh : ⁅cartanH, w⁆ = (μ - 2 * (n : ℂ)) • w) :
    w ∈ Submodule.span ℂ {((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v} := by
  classical
  let H := LieModule.toEnd ℂ compactLie U cartanH
  let A := Set.range (fun m : {m : ℕ // m ≠ n} ↦ μ - 2 * (m.val : ℂ))
  let R := ⨆ z ∈ A, H.eigenspace z
  have hinj : Function.Injective (fun m : ℕ ↦ μ - 2 * (m : ℂ)) := by
    intro a b hab
    have he : (a : ℂ) = (b : ℂ) := by linear_combination -(1 / 2 : ℂ) * hab
    exact Nat.cast_injective he
  have hμ : μ - 2 * (n : ℂ) ∉ A := by
    rintro ⟨⟨m, hm⟩, he⟩
    exact hm (hinj he)
  have hd : Disjoint (H.eigenspace (μ - 2 * (n : ℂ))) R :=
    H.eigenspaces_iSupIndep.disjoint_biSup hμ
  have hle : (LieSubmodule.lieSpan ℂ compactLie {v}).toSubmodule ≤
      Submodule.span ℂ {((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v} ⊔ R := by
    rw [← Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans μ v P]
    apply Submodule.span_le.mpr
    rintro z ⟨m, rfl⟩
    by_cases hm : m = n
    · subst m
      apply Submodule.mem_sup_left
      exact Submodule.mem_span_singleton_self _
    ·
      apply Submodule.mem_sup_right
      apply Submodule.mem_iSup_of_mem (μ - 2 * (m : ℂ))
      apply Submodule.mem_iSup_of_mem (Set.mem_range_self (⟨m, hm⟩ : {m : ℕ // m ≠ n}))
      apply Module.End.mem_eigenspace_iff.mpr
      exact P.lie_h_pow_toEnd_f m
  have hvH : Submodule.span ℂ {((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v} ≤
      H.eigenspace (μ - 2 * (n : ℂ)) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Module.End.mem_eigenspace_iff.mpr (P.lie_h_pow_toEnd_f n)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hw)
  have hwH : w ∈ H.eigenspace (μ - 2 * (n : ℂ)) := Module.End.mem_eigenspace_iff.mpr hh
  have hbH : b ∈ H.eigenspace (μ - 2 * (n : ℂ)) := by
    have he : w - a = b := by rw [← hab]; abel
    rw [← he]
    exact (H.eigenspace (μ - 2 * (n : ℂ))).sub_mem hwH (hvH ha)
  have hb0 := Submodule.disjoint_def.mp hd b hbH hb
  rw [hb0, add_zero] at hab
  simpa only [hab] using ha

/-- The highest eigenspace in a cyclic highest-weight submodule is a line. -/
theorem highest_eigenline_in_lieSpan (μ : ℂ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v μ) (w : U)
    (hw : w ∈ LieSubmodule.lieSpan ℂ compactLie {v})
    (hh : ⁅cartanH, w⁆ = μ • w) : w ∈ Submodule.span ℂ {v} := by
  simpa using eigenline_in_lieSpan μ v P 0 w hw (by simpa using hh)

/-- A finite-dimensional cyclic highest-weight representation of the
three-dimensional orthogonal Lie algebra is irreducible. -/
theorem generated_highest_irreducible [Module.Finite ℂ U] (N : ℕ) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (N : ℂ)) :
    LieModule.IsIrreducible ℂ compactLie (LieSubmodule.lieSpan ℂ compactLie {v}) := by
  let S := LieSubmodule.lieSpan ℂ compactLie ({v} : Set U)
  let vS : S := ⟨v, LieSubmodule.subset_lieSpan (Set.mem_singleton v)⟩
  have hvS : vS ≠ 0 := by
    intro h
    exact P.ne_zero (congrArg Subtype.val h)
  let _ : Nontrivial S := nontrivial_of_ne vS 0 hvS
  apply LieModule.IsIrreducible.mk
  intro T hT
  let _ : Nontrivial T := (LieSubmodule.nontrivial_iff_ne_bot ℂ compactLie S).mpr hT
  obtain ⟨ν, w, _, Q⟩ := compact_sl2.exists_hasPrimitiveVectorWith (R := ℂ) (M := T)
  have Q' : compact_sl2.HasPrimitiveVectorWith w.val.val ν := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply Q.ne_zero
      apply Subtype.ext
      exact Subtype.ext h
    · exact congrArg (fun z : T ↦ z.val.val) Q.lie_h
    · exact congrArg (fun z : T ↦ z.val.val) Q.lie_e
  have hν := compactCasimir_on_highest_string ν w.val.val Q' 0
  simp only [pow_zero, Module.End.one_apply] at hν
  have hN := compactCasimir_on_generated_highest (N : ℂ) v P w.val.val w.val.property
  have he : ν * (ν + 2) / 4 = (N : ℂ) * ((N : ℂ) + 2) / 4 :=
    smul_left_injective ℂ Q'.ne_zero (hν.symm.trans hN)
  obtain ⟨n, hn⟩ := Q.exists_nat
  have hfac : ((n : ℂ) - (N : ℂ)) * ((n : ℂ) + (N : ℂ) + 2) = 0 := by
    rw [hn] at he
    linear_combination 4 * he
  have hpos : (n : ℂ) + (N : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (by omega : n + N + 2 ≠ 0)
  have hnN : n = N := Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos))
  have hνN : ν = (N : ℂ) := hn.trans (congrArg (Nat.cast : ℕ → ℂ) hnN)
  have hline := highest_eigenline_in_lieSpan (N : ℂ) v P w.val.val w.val.property
    (by simpa only [hνN] using Q'.lie_h)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hline
  have hc0 : c ≠ 0 := by
    intro h
    apply Q'.ne_zero
    rw [h, zero_smul] at hc
    exact hc.symm
  have hcv : c • vS = w.val := Subtype.ext hc
  have hvT : vS ∈ T := by
    have hcw : c • vS ∈ T := hcv.symm ▸ w.property
    exact (T.toSubmodule.smul_mem_iff hc0).mp hcw
  have hST : S ≤ T.map S.incl := by
    apply LieSubmodule.lieSpan_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact (LieSubmodule.mem_map _).mpr ⟨vS, hvT, rfl⟩
  apply top_unique
  intro z _
  obtain ⟨y, hy, hyz⟩ := (LieSubmodule.mem_map (z : U)).mp (hST z.property)
  have heq : y = z := Subtype.ext hyz
  simpa only [heq] using hy

end ClassicalFPP.SectionFour.RealPlane
