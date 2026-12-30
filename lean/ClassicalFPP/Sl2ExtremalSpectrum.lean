import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open LieModule Module

namespace ClassicalFPP.Sl2Spectrum

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  {h e f : g}

/-- A primitive vector with negative real highest weight has an infinite nonzero lowering string. -/
theorem lowering_string_ne_zero (ht : IsSl2Triple h e f) (μ : ℂ) (v : V)
    (P : ht.HasPrimitiveVectorWith v μ) (hμ : μ.re < 0) (n : ℕ) :
    ((LieModule.toEnd ℂ g V f) ^ n) v ≠ 0 := by
  induction n with
  | zero => simpa using P.ne_zero
  | succ n ih =>
    intro hz
    have hc₁ : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hc₂ : μ - (n : ℂ) ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have he := P.lie_e_pow_succ_toEnd_f n
    rw [hz, lie_zero] at he
    exact ih ((smul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hc₁ hc₂))

/-- The lowering string is the original cyclic Lie submodule. -/
theorem highest_string_lieSpan (ht : IsSl2Triple h e f)
    (hspan : ht.toLieSubalgebra ℂ = ⊤) (μ : ℂ) (v : V)
    (P : ht.HasPrimitiveVectorWith v μ) :
    Submodule.span ℂ (Set.range (fun n : ℕ ↦ ((LieModule.toEnd ℂ g V f) ^ n) v)) =
      (LieSubmodule.lieSpan ℂ g ({v} : Set V)).toSubmodule := by
  let ψ (n : ℕ) := ((LieModule.toEnd ℂ g V f) ^ n) v
  let W := Submodule.span ℂ (Set.range ψ)
  have hm (n : ℕ) : ψ n ∈ W := Submodule.subset_span (Set.mem_range_self n)
  have stable (X : g) (hX : ∀ n, ⁅X, ψ n⁆ ∈ W) (w : V) (hw : w ∈ W) :
      ⁅X, w⁆ ∈ W := by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨n, rfl⟩ := hw; exact hX n
    | zero => simpa only [lie_zero] using W.zero_mem
    | add w z hw hz ihw ihz => rw [lie_add]; exact W.add_mem ihw ihz
    | smul a w hw ih => rw [lie_smul]; exact W.smul_mem a ih
  have hh (w : V) (hw : w ∈ W) : ⁅h, w⁆ ∈ W := stable h (fun n ↦ by
    change ⁅h, ((LieModule.toEnd ℂ g V f) ^ n) v⁆ ∈ W
    rw [P.lie_h_pow_toEnd_f]
    exact W.smul_mem _ (hm n)) w hw
  have hf (w : V) (hw : w ∈ W) : ⁅f, w⁆ ∈ W := stable f (fun n ↦ by
    change ⁅f, ((LieModule.toEnd ℂ g V f) ^ n) v⁆ ∈ W
    rw [P.lie_f_pow_toEnd_f]
    exact hm (n + 1)) w hw
  have he (w : V) (hw : w ∈ W) : ⁅e, w⁆ ∈ W := stable e (fun n ↦ by
    cases n with
    | zero => simpa only [ψ, pow_zero, Module.End.one_apply, P.lie_e] using W.zero_mem
    | succ n =>
      change ⁅e, ((LieModule.toEnd ℂ g V f) ^ (n + 1)) v⁆ ∈ W
      rw [P.lie_e_pow_succ_toEnd_f]
      exact W.smul_mem _ (hm n)) w hw
  let S : LieSubmodule ℂ g V :=
    { W with
      lie_mem := by
        intro X w hw
        have hX : X ∈ ht.toLieSubalgebra ℂ := by rw [hspan]; trivial
        obtain ⟨a, b, c, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hX
        rw [ht.lie_e_f] at hX
        rw [hX, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
        exact W.add_mem (W.add_mem (W.smul_mem a (he w hw)) (W.smul_mem b (hf w hw)))
          (W.smul_mem c (hh w hw)) }
  have hv : v ∈ S := by
    change v ∈ W
    simpa only [ψ, pow_zero, Module.End.one_apply] using hm 0
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨n, rfl⟩
    change ((LieModule.toEnd ℂ g V f) ^ n) v ∈ LieSubmodule.lieSpan ℂ g ({v} : Set V)
    induction n with
    | zero =>
      simp only [pow_zero, Module.End.one_apply]
      exact LieSubmodule.subset_lieSpan (Set.mem_singleton v)
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact (LieSubmodule.lieSpan ℂ g ({v} : Set V)).lie_mem ih
  · exact (show LieSubmodule.lieSpan ℂ g ({v} : Set V) ≤ S from
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hv))

variable [LieModule.IsIrreducible ℂ g V]

/-- The original lowering string spans an irreducible module; no finite-dimensionality is assumed. -/
theorem highest_string_span (ht : IsSl2Triple h e f)
    (hspan : ht.toLieSubalgebra ℂ = ⊤) (μ : ℂ) (v : V)
    (P : ht.HasPrimitiveVectorWith v μ) :
    Submodule.span ℂ (Set.range (fun n : ℕ ↦ ((LieModule.toEnd ℂ g V f) ^ n) v)) = ⊤ := by
  rw [highest_string_lieSpan ht hspan μ v P]
  have hs : LieSubmodule.lieSpan ℂ g ({v} : Set V) ≠ ⊥ := by
    intro hs
    have hv : v ∈ LieSubmodule.lieSpan ℂ g ({v} : Set V) :=
      LieSubmodule.subset_lieSpan (Set.mem_singleton v)
    rw [hs, LieSubmodule.mem_bot] at hv
    exact P.ne_zero hv
  exact congrArg LieSubmodule.toSubmodule ((eq_bot_or_eq_top _).resolve_left hs)

/-- Every eigenvalue belongs to the original highest-weight string. -/
theorem highest_eigenvalue_mem_string (ht : IsSl2Triple h e f)
    (hspan : ht.toLieSubalgebra ℂ = ⊤) (μ : ℂ) (v : V)
    (P : ht.HasPrimitiveVectorWith v μ) (u : ℂ)
    (hu : (LieModule.toEnd ℂ g V h).HasEigenvalue u) :
    ∃ n : ℕ, u = μ - 2 * (n : ℂ) := by
  classical
  let T := LieModule.toEnd ℂ g V h
  let A := Set.range (fun n : ℕ ↦ μ - 2 * (n : ℂ))
  let S := ⨆ z ∈ A, T.eigenspace z
  have hle : Submodule.span ℂ (Set.range (fun n : ℕ ↦
      ((LieModule.toEnd ℂ g V f) ^ n) v)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro w ⟨n, rfl⟩
    apply Submodule.mem_iSup_of_mem (μ - 2 * (n : ℂ))
    apply Submodule.mem_iSup_of_mem (Set.mem_range_self n)
    exact Module.End.mem_eigenspace_iff.mpr (P.lie_h_pow_toEnd_f n)
  rw [highest_string_span ht hspan μ v P] at hle
  by_contra hbad
  have hn : u ∉ A := by
    rintro ⟨n, hn⟩
    exact hbad ⟨n, hn.symm⟩
  obtain ⟨w, hw⟩ := hu.exists_hasEigenvector
  have hd : Disjoint (T.eigenspace u) S := T.eigenspaces_iSupIndep.disjoint_biSup hn
  exact hw.2 (Submodule.disjoint_def.mp hd w hw.1 (hle Submodule.mem_top))

/-- A negative highest weight gives the complete infinite descending spectrum. -/
theorem highest_spectrum (ht : IsSl2Triple h e f)
    (hspan : ht.toLieSubalgebra ℂ = ⊤) (μ : ℂ) (v : V)
    (P : ht.HasPrimitiveVectorWith v μ) (hμ : μ.re < 0) (u : ℂ) :
    (LieModule.toEnd ℂ g V h).HasEigenvalue u ↔ ∃ n : ℕ, u = μ - 2 * (n : ℂ) := by
  constructor
  · exact highest_eigenvalue_mem_string ht hspan μ v P u
  · rintro ⟨n, rfl⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := ((LieModule.toEnd ℂ g V f) ^ n) v)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (P.lie_h_pow_toEnd_f n),
      lowering_string_ne_zero ht μ v P hμ n⟩

/-- A positive lowest weight gives the complete infinite ascending spectrum. -/
theorem lowest_spectrum (ht : IsSl2Triple h e f)
    (hspan : ht.toLieSubalgebra ℂ = ⊤) (k : ℝ) (hk : 0 < k) (v : V)
    (hv : v ≠ 0) (hh : ⁅h, v⁆ = (k : ℂ) • v) (hf : ⁅f, v⁆ = 0) (u : ℂ) :
    (LieModule.toEnd ℂ g V h).HasEigenvalue u ↔ ∃ n : ℕ, u = (k : ℂ) + 2 * (n : ℂ) := by
  have hs : ht.symm.toLieSubalgebra ℂ = ⊤ := by
    apply top_unique
    intro X _
    have hX : X ∈ ht.toLieSubalgebra ℂ := by rw [hspan]; trivial
    obtain ⟨a, b, c, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hX
    apply IsSl2Triple.mem_toLieSubalgebra_iff.mpr
    refine ⟨b, a, -c, ?_⟩
    rw [ht.lie_e_f] at hX
    rw [ht.symm.lie_e_f, hX]
    module
  have P : ht.symm.HasPrimitiveVectorWith v (-(k : ℂ)) :=
    ⟨hv, by rw [neg_lie, hh, neg_smul], hf⟩
  have hz := highest_spectrum ht.symm hs (-(k : ℂ)) v P (by simpa using neg_neg_of_pos hk) (-u)
  have hneg : LieModule.toEnd ℂ g V (-h) = -LieModule.toEnd ℂ g V h := map_neg _ h
  rw [hneg, Module.End.hasEigenvalue_neg_iff, neg_neg] at hz
  rw [hz]
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩ <;> linear_combination -hn

end ClassicalFPP.Sl2Spectrum
