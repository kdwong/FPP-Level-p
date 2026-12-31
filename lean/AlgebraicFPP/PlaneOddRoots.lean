import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrefixNorm

/-! The coordinates of negative compact roots on the first odd plane. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven
open SectionSix RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing


variable {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (E : Basis (Fin r ⊕ Fin b) ℂ V)

private theorem integral_axis {n t : ℕ} (f : Fin n → Dual ℂ V)
    {Z : V} (hz : ∀ i, ∃ m : ℤ, f i Z = (m:ℂ)) {γ : Dual ℂ V}
    (hg : γ ∈ compactRowCoordinateRoots (Fin t) f) :
    ∃ m : ℤ, γ Z = (m:ℂ) := by
  choose m hm using hz
  rcases hg.2 with ⟨_,i,rfl|rfl⟩|⟨i,j,_,rfl|rfl|rfl⟩
  · exact ⟨_,hm i⟩
  · exact ⟨-m i,by rw [LinearMap.neg_apply,hm,Int.cast_neg]⟩
  · exact ⟨m i - m j,by rw [LinearMap.sub_apply,hm,hm,Int.cast_sub]⟩
  · exact ⟨m i + m j,by rw [LinearMap.add_apply,hm,hm,Int.cast_add]⟩
  · exact ⟨-(m i + m j),by rw [LinearMap.neg_apply,LinearMap.add_apply,hm,hm,Int.cast_neg,Int.cast_add]⟩

theorem PlaneChamber.first_odd [NeZero b] {H : V} (h : PlaneChamber E H)
    {γ : Dual ℂ V}
    (hg : γ ∈ compactRowCoordinateRoots (Fin 0) (fun i ↦ E.dualBasis (.inl i)) ∪
      compactRowCoordinateRoots (Fin 1) (fun i ↦ E.dualBasis (.inr i)))
    (hn : (γ H).re < 0) :
    ∃ n : ℕ, γ (E (.inr 0)) = -(n : ℂ) := by
  have ht (i : Fin b) : E.dualBasis (.inr i) (E (.inr 0)) = if i.val < 1 then 1 else 0 := by
    by_cases hi : i = 0
    · subst i; simp
    have : ¬ i.val < 1 := by
      intro hs
      exact hi (Fin.ext (by rw [Fin.val_zero]; omega))
    simp [this,hi]
  have ht' (i : Fin r) : E.dualBasis (.inl i) (E (.inr 0)) = if i.val < 0 then 1 else 0 := by simp
  have he : ∃ m : ℤ, γ (E (.inr 0)) = (m:ℂ) ∧ (γ (E (.inr 0))).re ≤ 0 := by
    rcases hg with hg|hg
    · obtain ⟨m,hm⟩ := integral_axis _ (Z := E (.inr 0)) (fun i ↦ ⟨0,by simp⟩) hg
      exact ⟨m,hm,prefix_weakly_dominant _ (fun _ ↦ h.positive _) h.left ht' hg hn⟩
    obtain ⟨m,hm⟩ := integral_axis _ (Z := E (.inr 0))
      (fun i ↦ ⟨if i.val < 1 then 1 else 0,by rw [ht];split <;> simp⟩) hg
    exact ⟨m,hm,prefix_weakly_dominant _ (fun _ ↦ h.positive _) h.right ht hg hn⟩
  obtain ⟨m,hm,hm'⟩ := he
  rw [hm,Complex.intCast_re] at hm'
  have hm₀ : m ≤ 0 := by exact_mod_cast hm'
  refine ⟨(-m).toNat,?_⟩
  rw [hm,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg]

end ClassicalFPP.SectionSeven
