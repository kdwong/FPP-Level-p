import ClassicalFPP.Sl2ExtremalSpectrum
import Mathlib.Tactic.Ring

/-! The two extremal strings of the inducing plane, with their actual eigenlines. -/

noncomputable section
open LieModule Module

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

section Eigenvectors

variable {D ι : Type*} [AddCommGroup D] [Module ℂ D]

theorem spanning_eigenline_of_unique_index (H : Module.End ℂ D) (v : ι → D) (ν : ι → ℂ)
    (hv : ∀ i, H (v i) = ν i • v i)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤) (i : ι) (hν : ∀ j, ν j = ν i → j = i) (w : D)
    (hw : H w = ν i • w) : w ∈ Submodule.span ℂ {v i} := by
  classical
  let A := Set.range (fun j : {j : ι // j ≠ i} ↦ ν j.val)
  let R := ⨆ z ∈ A, H.eigenspace z
  have hμ : ν i ∉ A := by
    rintro ⟨⟨j, hj⟩, he⟩
    exact hj (hν j he)
  have hd : Disjoint (H.eigenspace (ν i)) R := H.eigenspaces_iSupIndep.disjoint_biSup hμ
  have hle : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ {v i} ⊔ R := by
    apply Submodule.span_le.mpr
    rintro z ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    · apply Submodule.mem_sup_right
      apply Submodule.mem_iSup_of_mem (ν j)
      apply Submodule.mem_iSup_of_mem (Set.mem_range_self (⟨j, hj⟩ : {j : ι // j ≠ i}))
      exact Module.End.mem_eigenspace_iff.mpr (hv j)
  rw [hspan] at hle
  have hvH : Submodule.span ℂ {v i} ≤ H.eigenspace (ν i) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Module.End.mem_eigenspace_iff.mpr (hv i)
  have hwm : w ∈ Submodule.span ℂ {v i} ⊔ R := hle Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hwm
  have hwH : w ∈ H.eigenspace (ν i) := Module.End.mem_eigenspace_iff.mpr hw
  have hbH : b ∈ H.eigenspace (ν i) := by
    have he : w - a = b := by rw [← hab]; abel
    rw [← he]
    exact (H.eigenspace (ν i)).sub_mem hwH (hvH ha)
  have hb0 := Submodule.disjoint_def.mp hd b hbH hb
  rw [hb0, add_zero] at hab
  simpa only [hab] using ha

theorem spanning_eigenline (H : Module.End ℂ D) (v : ι → D) (ν : ι → ℂ)
    (hν : Function.Injective ν) (hv : ∀ i, H (v i) = ν i • v i)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤) (i : ι) (w : D)
    (hw : H w = ν i • w) : w ∈ Submodule.span ℂ {v i} :=
  spanning_eigenline_of_unique_index H v ν hv hspan i (fun _ h ↦ hν h) w hw

theorem spanning_eigenvalue_mem (H : Module.End ℂ D) (v : ι → D) (ν : ι → ℂ)
    (hv : ∀ i, H (v i) = ν i • v i)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤) (ξ : ℂ) (w : D)
    (hw0 : w ≠ 0) (hw : H w = ξ • w) : ∃ i, ξ = ν i := by
  classical
  let A := Set.range ν
  let R := ⨆ z ∈ A, H.eigenspace z
  have hle : Submodule.span ℂ (Set.range v) ≤ R := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    apply Submodule.mem_iSup_of_mem (ν i)
    apply Submodule.mem_iSup_of_mem (Set.mem_range_self i)
    exact Module.End.mem_eigenspace_iff.mpr (hv i)
  rw [hspan] at hle
  by_contra hbad
  have hξ : ξ ∉ A := by
    rintro ⟨i, hi⟩
    exact hbad ⟨i, hi.symm⟩
  have hd : Disjoint (H.eigenspace ξ) R := H.eigenspaces_iSupIndep.disjoint_biSup hξ
  exact hw0 (Submodule.disjoint_def.mp hd w (Module.End.mem_eigenspace_iff.mpr hw)
    (hle Submodule.mem_top))

end Eigenvectors

section ExtremalStrings

variable {g D : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup D] [Module ℂ D] [LieRingModule g D] [LieModule ℂ g D]
  {h e f : g}

def extremalStrings (e f : g) (vp vm : D) : ℕ ⊕ ℕ → D :=
  Sum.elim (fun n ↦ ((LieModule.toEnd ℂ g D e) ^ n) vp)
    (fun n ↦ ((LieModule.toEnd ℂ g D f) ^ n) vm)

def extremalWeights (k : ℝ) : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun n ↦ (k : ℂ) + 2 * (n : ℂ)) (fun n ↦ -(k : ℂ) - 2 * (n : ℂ))

theorem sl2_symmetric_span (ht : IsSl2Triple h e f) (hs : ht.toLieSubalgebra ℂ = ⊤) :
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

theorem extremalWeights_injective (k : ℝ) (hk : 0 < k) : Function.Injective (extremalWeights k) := by
  intro i j he
  rcases i with a | a <;> rcases j with b | b
  · change (k : ℂ) + 2 * (a : ℂ) = (k : ℂ) + 2 * (b : ℂ) at he
    have hc : (a : ℂ) = (b : ℂ) := by linear_combination (1 / 2 : ℂ) * he
    exact congrArg Sum.inl (Nat.cast_injective hc)
  · have hr := congrArg Complex.re he
    norm_num [extremalWeights] at hr
    have ha := Nat.cast_nonneg (α := ℝ) a
    have hb := Nat.cast_nonneg (α := ℝ) b
    exfalso
    linarith
  · have hr := congrArg Complex.re he
    norm_num [extremalWeights] at hr
    have ha := Nat.cast_nonneg (α := ℝ) a
    have hb := Nat.cast_nonneg (α := ℝ) b
    exfalso
    linarith
  · change -(k : ℂ) - 2 * (a : ℂ) = -(k : ℂ) - 2 * (b : ℂ) at he
    have hc : (a : ℂ) = (b : ℂ) := by linear_combination -(1 / 2 : ℂ) * he
    exact congrArg Sum.inr (Nat.cast_injective hc)

theorem extremalStrings_eigenvectors (ht : IsSl2Triple h e f) (k : ℝ) (vp vm : D)
    (Pp : ht.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : ht.HasPrimitiveVectorWith vm (-(k : ℂ))) (i : ℕ ⊕ ℕ) :
    ⁅h, extremalStrings e f vp vm i⁆ = extremalWeights k i • extremalStrings e f vp vm i := by
  rcases i with n | n
  · have hc := Pp.lie_h_pow_toEnd_f n
    rw [neg_lie, neg_eq_iff_eq_neg, ← neg_smul] at hc
    change ⁅h, ((LieModule.toEnd ℂ g D e) ^ n) vp⁆ =
      ((k : ℂ) + 2 * (n : ℂ)) • ((LieModule.toEnd ℂ g D e) ^ n) vp
    convert hc using 1 <;> congr 1 <;> ring
  · exact Pm.lie_h_pow_toEnd_f n

theorem extremalStrings_span (ht : IsSl2Triple h e f) (hs : ht.toLieSubalgebra ℂ = ⊤)
    (k : ℝ) (vp vm : D)
    (Pp : ht.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : ht.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ g ({vp, vm} : Set D) = ⊤) :
    Submodule.span ℂ (Set.range (extremalStrings e f vp vm)) = ⊤ := by
  let L := Submodule.span ℂ (Set.range (extremalStrings e f vp vm))
  have hp : (LieSubmodule.lieSpan ℂ g {vp}).toSubmodule ≤ L := by
    rw [← Sl2Spectrum.highest_string_lieSpan ht.symm (sl2_symmetric_span ht hs) (-(k : ℂ)) vp Pp]
    apply Submodule.span_le.mpr
    rintro z ⟨n, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (Sum.inl n))
  have hm : (LieSubmodule.lieSpan ℂ g {vm}).toSubmodule ≤ L := by
    rw [← Sl2Spectrum.highest_string_lieSpan ht hs (-(k : ℂ)) vm Pm]
    apply Submodule.span_le.mpr
    rintro z ⟨n, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (Sum.inr n))
  have hsup : LieSubmodule.lieSpan ℂ g {vp} ⊔ LieSubmodule.lieSpan ℂ g {vm} = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply LieSubmodule.lieSpan_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]
      exact (show LieSubmodule.lieSpan ℂ g {vp} ≤
          LieSubmodule.lieSpan ℂ g {vp} ⊔ LieSubmodule.lieSpan ℂ g {vm} from le_sup_left)
        (LieSubmodule.subset_lieSpan (Set.mem_singleton _))
    · rw [hz]
      exact (show LieSubmodule.lieSpan ℂ g {vm} ≤
          LieSubmodule.lieSpan ℂ g {vp} ⊔ LieSubmodule.lieSpan ℂ g {vm} from le_sup_right)
        (LieSubmodule.subset_lieSpan (Set.mem_singleton _))
  have hL : (LieSubmodule.lieSpan ℂ g {vp} ⊔ LieSubmodule.lieSpan ℂ g {vm}).toSubmodule ≤ L := by
    rw [LieSubmodule.sup_toSubmodule]
    exact sup_le hp hm
  rw [hsup, LieSubmodule.top_toSubmodule] at hL
  exact top_unique hL

/-- Every eigenvector in the closed interval between the two extremal
weights belongs to the original two extremal lines. -/
theorem middle_eigenvector_in_extremal_span (ht : IsSl2Triple h e f)
    (hs : ht.toLieSubalgebra ℂ = ⊤) (k : ℝ) (hk : 0 < k) (vp vm : D)
    (Pp : ht.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : ht.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ g ({vp, vm} : Set D) = ⊤)
    (ξ : ℂ) (hlo : -k ≤ ξ.re) (hhi : ξ.re ≤ k) (w : D) (hw : ⁅h, w⁆ = ξ • w) :
    w ∈ Submodule.span ℂ ({vp, vm} : Set D) := by
  by_cases hw0 : w = 0
  · rw [hw0]
    exact Submodule.zero_mem _
  have hspan := extremalStrings_span ht hs k vp vm Pp Pm hgen
  have heigen := extremalStrings_eigenvectors ht k vp vm Pp Pm
  obtain ⟨i, hi⟩ := spanning_eigenvalue_mem (LieModule.toEnd ℂ g D h)
    (extremalStrings e f vp vm) (extremalWeights k) heigen hspan ξ w hw0 hw
  have he : ⁅h, w⁆ = extremalWeights k i • w := by rw [← hi]; exact hw
  have hline := spanning_eigenline (LieModule.toEnd ℂ g D h)
    (extremalStrings e f vp vm) (extremalWeights k) (extremalWeights_injective k hk)
    heigen hspan i w he
  rcases i with n | n
  all_goals
    have hr := congrArg Complex.re hi
    norm_num [extremalWeights] at hr
    have hn0 := Nat.cast_nonneg (α := ℝ) n
    have hnR : (n : ℝ) = 0 := by linarith
    have hn : n = 0 := by exact_mod_cast hnR
    subst n
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hline
    simp only [extremalStrings, Sum.elim_inl, Sum.elim_inr, pow_zero, Module.End.one_apply] at hc
    rw [← hc]
    exact (Submodule.span ℂ ({vp, vm} : Set D)).smul_mem c (Submodule.subset_span (by simp))

end ExtremalStrings

end ClassicalFPP.SectionFour.RealPlane
