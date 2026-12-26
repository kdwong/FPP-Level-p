import ClassicalFPP.Sl2ExtremalSpectrum
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open LieModule Module

namespace ClassicalFPP.Sl2Spectrum

/-- The two oriented strings beginning at the real weights `k` and `-k`. -/
def twoSidedWeights (k : ℝ) : Set ℂ :=
  {u | ∃ n : ℕ, u = (k : ℂ) + 2 * (n : ℂ) ∨ u = -(k : ℂ) - 2 * (n : ℂ)}

private theorem abs_re_ge_of_mem_twoSidedWeights (k : ℝ) (u : ℂ)
    (hu : u ∈ twoSidedWeights k) : k ≤ |u.re| := by
  obtain ⟨n, hn | hn⟩ := hu
  all_goals
    have hr := congrArg Complex.re hn
    norm_num at hr
    have hn0 := Nat.cast_nonneg (α := ℝ) n
    have h₁ := le_abs_self u.re
    have h₂ := neg_le_abs u.re
    linarith


variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  {h e f : g}

private theorem spans_symm (ht : IsSl2Triple h e f) (hs : ht.toLieSubalgebra ℂ = ⊤) :
    ht.symm.toLieSubalgebra ℂ = ⊤ := by
  apply top_unique
  intro X _
  have hX : X ∈ ht.toLieSubalgebra ℂ := by rw [hs]; trivial
  obtain ⟨a, b, c, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hX
  apply IsSl2Triple.mem_toLieSubalgebra_iff.mpr
  refine ⟨b, a, -c, ?_⟩
  rw [ht.lie_e_f] at hX
  rw [ht.symm.lie_e_f, hX]
  module

private theorem cyclic_le_twoSided_eigenspaces
    (ht : IsSl2Triple h e f) (hs : ht.toLieSubalgebra ℂ = ⊤) (k : ℝ) (v : V)
    (hv : ht.HasPrimitiveVectorWith v (-(k : ℂ)) ∨
      ht.symm.HasPrimitiveVectorWith v (-(k : ℂ))) :
    (LieSubmodule.lieSpan ℂ g ({v} : Set V)).toSubmodule ≤
      ⨆ u ∈ twoSidedWeights k, (LieModule.toEnd ℂ g V h).eigenspace u := by
  rcases hv with P | P
  · rw [← highest_string_lieSpan ht hs (-(k : ℂ)) v P]
    apply Submodule.span_le.mpr
    rintro w ⟨n, rfl⟩
    apply Submodule.mem_iSup_of_mem (-(k : ℂ) - 2 * (n : ℂ))
    apply Submodule.mem_iSup_of_mem (show -(k : ℂ) - 2 * (n : ℂ) ∈ twoSidedWeights k from
      ⟨n, Or.inr rfl⟩)
    exact Module.End.mem_eigenspace_iff.mpr (P.lie_h_pow_toEnd_f n)
  · rw [← highest_string_lieSpan ht.symm (spans_symm ht hs) (-(k : ℂ)) v P]
    apply Submodule.span_le.mpr
    rintro w ⟨n, rfl⟩
    apply Submodule.mem_iSup_of_mem ((k : ℂ) + 2 * (n : ℂ))
    apply Submodule.mem_iSup_of_mem (show (k : ℂ) + 2 * (n : ℂ) ∈ twoSidedWeights k from
      ⟨n, Or.inl rfl⟩)
    apply Module.End.mem_eigenspace_iff.mpr
    have hc := P.lie_h_pow_toEnd_f n
    rw [neg_lie, neg_eq_iff_eq_neg, ← neg_smul] at hc
    convert hc using 1 <;> congr 1 <;> ring

/-- An arbitrary family of original extremal generators gives the same two-sided weight bound. -/
theorem spectrum_of_extremal_generators
    (ht : IsSl2Triple h e f) (hs : ht.toLieSubalgebra ℂ = ⊤) (k : ℝ)
    {ι : Type*} (v : ι → V) (hgen : LieSubmodule.lieSpan ℂ g (Set.range v) = ⊤)
    (hv : ∀ i, ht.HasPrimitiveVectorWith (v i) (-(k : ℂ)) ∨
      ht.symm.HasPrimitiveVectorWith (v i) (-(k : ℂ)))
    (u : ℂ) (hu : (LieModule.toEnd ℂ g V h).HasEigenvalue u) : u ∈ twoSidedWeights k := by
  classical
  let T := LieModule.toEnd ℂ g V h
  let S := ⨆ z ∈ twoSidedWeights k, T.eigenspace z
  let N := ⨆ i : ι, LieSubmodule.lieSpan ℂ g ({v i} : Set V)
  have hN : N = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply LieSubmodule.lieSpan_le.mpr
    rintro w ⟨i, rfl⟩
    exact (le_iSup (fun j : ι ↦ LieSubmodule.lieSpan ℂ g ({v j} : Set V)) i)
      (LieSubmodule.subset_lieSpan (Set.mem_singleton (v i)))
  have hle : N.toSubmodule ≤ S := by
    dsimp only [N]
    rw [LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun i ↦ cyclic_le_twoSided_eigenspaces ht hs k (v i) (hv i)
  rw [hN, LieSubmodule.top_toSubmodule] at hle
  by_contra hn
  obtain ⟨w, hw⟩ := hu.exists_hasEigenvector
  have hd : Disjoint (T.eigenspace u) S := T.eigenspaces_iSupIndep.disjoint_biSup hn
  exact hw.2 (Submodule.disjoint_def.mp hd w hw.1 (hle Submodule.mem_top))

/-- Every spectator multiplicity is retained; irreducibility of the whole fibre is unnecessary. -/
theorem abs_re_ge_of_extremal_generators
    (ht : IsSl2Triple h e f) (hs : ht.toLieSubalgebra ℂ = ⊤) (k : ℝ)
    {ι : Type*} (v : ι → V) (hgen : LieSubmodule.lieSpan ℂ g (Set.range v) = ⊤)
    (hv : ∀ i, ht.HasPrimitiveVectorWith (v i) (-(k : ℂ)) ∨
      ht.symm.HasPrimitiveVectorWith (v i) (-(k : ℂ)))
    (u : ℂ) (hu : (LieModule.toEnd ℂ g V h).HasEigenvalue u) : k ≤ |u.re| := by
  exact abs_re_ge_of_mem_twoSidedWeights k u
    (spectrum_of_extremal_generators ht hs k v hgen hv u hu)

/-- Generation is needed only under the prescribed sl2 subalgebra of the full ambient algebra. -/
theorem spectrum_of_sl2_subalgebra_generators
    (ht : IsSl2Triple h e f) (k : ℝ) {ι : Type*} (v : ι → V)
    (hgen : LieSubmodule.lieSpan ℂ (ht.toLieSubalgebra ℂ) (Set.range v) = ⊤)
    (hv : ∀ i, ht.HasPrimitiveVectorWith (v i) (-(k : ℂ)) ∨
      ht.symm.HasPrimitiveVectorWith (v i) (-(k : ℂ)))
    (u : ℂ) (hu : (LieModule.toEnd ℂ g V h).HasEigenvalue u) : u ∈ twoSidedWeights k := by
  let a : ht.toLieSubalgebra ℂ := ⟨h, by
    change h ∈ Submodule.span ℂ ({e, f, h} : Set g)
    exact Submodule.subset_span (by simp)⟩
  let b : ht.toLieSubalgebra ℂ := ⟨e, by
    change e ∈ Submodule.span ℂ ({e, f, h} : Set g)
    exact Submodule.subset_span (by simp)⟩
  let c : ht.toLieSubalgebra ℂ := ⟨f, by
    change f ∈ Submodule.span ℂ ({e, f, h} : Set g)
    exact Submodule.subset_span (by simp)⟩
  have ht' : IsSl2Triple a b c :=
    ⟨fun hz ↦ ht.h_ne_zero (congrArg Subtype.val hz), Subtype.ext ht.lie_e_f,
      Subtype.ext ht.lie_h_e_nsmul, Subtype.ext ht.lie_h_f_nsmul⟩
  have hs : ht'.toLieSubalgebra ℂ = ⊤ := by
    apply top_unique
    intro X _
    obtain ⟨r, s, t, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp X.property
    exact IsSl2Triple.mem_toLieSubalgebra_iff.mpr ⟨r, s, t, Subtype.ext hX⟩
  have hv' : ∀ i, ht'.HasPrimitiveVectorWith (v i) (-(k : ℂ)) ∨
      ht'.symm.HasPrimitiveVectorWith (v i) (-(k : ℂ)) := by
    intro i
    rcases hv i with P | P
    · exact Or.inl ⟨P.ne_zero, P.lie_h, P.lie_e⟩
    · exact Or.inr ⟨P.ne_zero, P.lie_h, P.lie_e⟩
  exact spectrum_of_extremal_generators ht' hs k v hgen hv' u hu

/-- The full ambient algebra and all residual tensor multiplicities are retained. -/
theorem abs_re_ge_of_sl2_subalgebra_generators
    (ht : IsSl2Triple h e f) (k : ℝ) {ι : Type*} (v : ι → V)
    (hgen : LieSubmodule.lieSpan ℂ (ht.toLieSubalgebra ℂ) (Set.range v) = ⊤)
    (hv : ∀ i, ht.HasPrimitiveVectorWith (v i) (-(k : ℂ)) ∨
      ht.symm.HasPrimitiveVectorWith (v i) (-(k : ℂ)))
    (u : ℂ) (hu : (LieModule.toEnd ℂ g V h).HasEigenvalue u) : k ≤ |u.re| :=
  abs_re_ge_of_mem_twoSidedWeights k u (spectrum_of_sl2_subalgebra_generators ht k v hgen hv u hu)

end ClassicalFPP.Sl2Spectrum
