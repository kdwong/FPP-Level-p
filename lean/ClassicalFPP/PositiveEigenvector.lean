import ClassicalFPP.PositiveEigenvalue
import Mathlib.Topology.Connected.Basic

/-! Existence of a nonnegative eigenvector at or above a comparison eigenvalue. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (e : Y → Module.Dual ℝ E) (D : Module.End ℝ E) (d : ℝ)
  (S : Submodule ℝ E) (w : E)

/-- An invariant subspace containing a strictly positive vector detects
every real comparison eigenvalue whose eigenvector is visible at some
point. The operator need not be diagonalizable. -/
theorem exists_eigenvector
    (he : Continuous fun p : Y × E ↦ e p.1 p.2)
    (hm : Minimum e D) (hi : ∀ f ∈ S, D f ∈ S)
    (hs : w ∈ S) (hw : ∀ y, 0 < e y w)
    {P : E} {q : Y} (hq : 0 < e q P) (hP : D P = d • P) :
    ∃ f ∈ S, f ≠ 0 ∧ (∀ y, 0 ≤ e y f) ∧ ∃ a : ℝ, d ≤ a ∧ D f = a • f := by
  let U := locus D d S w {f | ∀ y, 0 ≤ e y f}
  let V := locus D d S w {g | ∃ y, e y g ≤ 0}
  have hU : IsClosed U := closed_locus D d S w (closed_nonnegative e he)
  have hV : IsClosed V := closed_locus D d S w (closed_nonpositive_somewhere e he)
  have hcov : Icc (0:ℝ) 1 ⊆ U ∪ V := by
    intro t _
    obtain ⟨f,c,hf⟩ := solution_exists D d S w hi hs t
    by_cases h : ∀ y, 0 ≤ e y f
    · exact Or.inl ⟨f,c,hf,h⟩
    obtain ⟨y,hy⟩ := not_forall.mp h
    exact Or.inr ⟨f,c,hf,y,(lt_of_not_ge hy).le⟩
  have h₀ : (0:ℝ) ∈ U := by
    have heq : pencil D d 0 w = (1:ℝ) • w := by simp [pencil_apply]
    obtain ⟨a,ha,hu⟩ := normalize D d S w 0 hs zero_le_one heq
      (fun h ↦ one_ne_zero (congrArg Prod.snd h))
    refine ⟨_,_,hu,fun y ↦ ?_⟩
    rw [map_smul,smul_eq_mul]
    exact (mul_pos ha (hw y)).le
  have h₁ : (1:ℝ) ∈ V := by
    obtain ⟨f,c,hf⟩ := solution_exists D d S w hi hs 1
    by_cases h : ∃ y, e y f ≤ 0
    · exact ⟨f,c,hf,h⟩
    have hp (y : Y) : 0 < e y f := lt_of_not_ge fun hy ↦ h ⟨y,hy⟩
    rcases hf.2.1.eq_or_lt with hc|hc
    · subst c
      refine ⟨-f,0,⟨S.neg_mem hf.1,le_rfl,?_,?_⟩,q,?_⟩
      · rw [map_neg,hf.2.2.1,zero_smul,neg_zero]
      · rw [show (-f,(0:ℝ)) = -(f,(0:ℝ)) by simp,norm_neg,hf.2.2.2]
      rw [map_neg]
      exact neg_nonpos.mpr (hp q).le
    have hg : pencil D d 1 (-P) = (0:ℝ) • w := by
      rw [map_neg,pencil_apply,hP]
      simp
    have hl : e q (-P) ≤ 0 := by rw [map_neg]; exact neg_nonpos.mpr hq.le
    have hn := (comparison e D d he hm hw zero_le_one hc le_rfl
      (fun y ↦ (hp y).le) hf.2.2.1 hg hl).2 q
    rw [map_neg] at hn
    exact (hq.not_ge (neg_nonneg.mp hn)).elim
  obtain ⟨t,ht,hu,hv⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc U V hU hV hcov
    ⟨0,⟨le_rfl,zero_le_one⟩,h₀⟩ ⟨1,⟨zero_le_one,le_rfl⟩,h₁⟩
  obtain ⟨f,hf,hp⟩ := kernel_of_intersection e D d S w he hm hw ht.1 hu hv
  obtain ⟨hne,ha⟩ := eigenvalue_of_kernel D d S w ht hf
  exact ⟨f,hf.1,hne,hp,ha⟩

end ClassicalFPP.PositiveResolvent
