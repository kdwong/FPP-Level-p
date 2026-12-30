import ClassicalFPP.PositiveClosed
import ClassicalFPP.PositiveComparison

/-! The two possible signs of normalized solutions and the kernel at a common parameter. -/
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

theorem closed_nonnegative (he : Continuous fun p : Y × E ↦ e p.1 p.2) :
    IsClosed {f | ∀ y, 0 ≤ e y f} := by
  rw [setOf_forall]
  exact isClosed_iInter fun y ↦ isClosed_le continuous_const
    (he.comp (continuous_const.prodMk continuous_id))

theorem closed_nonpositive_somewhere (he : Continuous fun p : Y × E ↦ e p.1 p.2) :
    IsClosed {f | ∃ y, e y f ≤ 0} := by
  apply closed_exists_compact (P := fun f y ↦ e y f ≤ 0)
  exact isClosed_le (he.comp continuous_swap) continuous_const

theorem kernel_of_intersection
    (he : Continuous fun p : Y × E ↦ e p.1 p.2)
    (hm : Minimum e D) (hw : ∀ y, 0 < e y w) {t : ℝ} (ht : 0 ≤ t)
    (hp : t ∈ locus D d S w {f | ∀ y, 0 ≤ e y f})
    (hn : t ∈ locus D d S w {g | ∃ y, e y g ≤ 0}) :
    ∃ f, Solution D d S w t f 0 ∧ ∀ y, 0 ≤ e y f := by
  obtain ⟨f,c,⟨hf,hc,heq,hunit⟩,hp⟩ := hp
  obtain ⟨g,b,⟨hg,hb,hgq,hunit'⟩,q,hq⟩ := hn
  rcases hc.eq_or_lt with h|h
  · subst c
    exact ⟨f,⟨hf,le_rfl,heq,hunit⟩,hp⟩
  obtain ⟨rfl,hn⟩ := comparison e D d he hm hw ht h hb hp heq hgq hq
  exact ⟨g,⟨hg,le_rfl,hgq,hunit'⟩,hn⟩

theorem eigenvalue_of_kernel {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {f : E} (hf : Solution D d S w t f 0) :
    f ≠ 0 ∧ ∃ a : ℝ, d ≤ a ∧ D f = a • f := by
  obtain ⟨_,_,he,hn⟩ := hf
  have hne : f ≠ 0 := by
    intro hz
    rw [hz,show ((0:E),(0:ℝ)) = (0:E × ℝ) from rfl,norm_zero] at hn
    exact zero_ne_one hn
  rw [pencil_apply,zero_smul,sub_eq_zero] at he
  have ht' : 0 < t := ht.1.lt_of_ne fun h ↦ hne (by simpa [← h] using he)
  refine ⟨hne,(1 - t + t*d)/t,(le_div_iff₀ ht').mpr ?_,?_⟩
  · rw [mul_comm d]
    exact le_add_of_nonneg_left (sub_nonneg.mpr ht.2)
  rw [div_eq_inv_mul,← smul_smul,he,inv_smul_smul₀ ht'.ne']

end ClassicalFPP.PositiveResolvent
