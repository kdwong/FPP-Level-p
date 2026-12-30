import AlgebraicFPP.AngularRootSymmetry

/-! A sequence of adjacent passages from a chamber to its negative. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

section

variable {ι : Type} [Fintype ι] (t : ι → ℝ)

def earlier (i : ι) : Finset ι := Finset.univ.filter (fun j ↦ t j < t i)

theorem earlier_iff (j i : ι) : j ∈ earlier t i ↔ t j < t i := by simp [earlier]

theorem ordered_induction (ht : Function.Injective t)
    {p : Finset ι → Prop} (h₀ : p ∅)
    (step : ∀ i, p (earlier t i) → p (insert i (earlier t i))) : p Finset.univ := by
  suffices h : ∀ S : Finset ι, (∀ i ∈ S, ∀ j, t j < t i → j ∈ S) → p S by
    exact h _ (fun _ _ _ _ ↦ Finset.mem_univ _)
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; exact h₀
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S t h
  have hs : S.erase i = earlier t i := by
    ext j
    rw [Finset.mem_erase, earlier_iff]
    constructor
    · exact fun hj ↦ lt_of_le_of_ne (hm _ hj.2) (fun e ↦ hj.1 (ht e))
    · exact fun hj ↦ ⟨fun e ↦ (ne_of_lt hj) (congrArg t e), hS _ hi _ hj⟩
  have hp := ih _ (Finset.erase_ssubset hi)
  rw [hs] at hp
  have h' := step i (hp (fun j hj k hk ↦ (earlier_iff _ _ _).mpr
    (hk.trans ((earlier_iff _ _ _).mp hj))))
  rwa [← hs, Finset.insert_erase hi] at h'

end

/-- The new half sum after changing precisely the signs in S. -/
def half (S : Finset (Pos C)) := C.rho - ∑ i ∈ S, root C i

theorem half_empty : half C ∅ = C.rho := by simp [half]

theorem half_insert (S : Finset (Pos C)) (i : Pos C) (hi : i ∉ S) :
    half C (insert i S) = half C S - root C i := by
  rw [half, Finset.sum_insert hi, half]
  abel

theorem half_univ : half C Finset.univ = -C.rho := by
  let p (a : C.h.root) := 0 < (a.1 C.positiveElement).re
  have h : (∑ i : Pos C, root C i) = ∑ a ∈ Finset.univ.filter p, C.rootSystem.root a := by
    simpa only [Finset.subtype_univ, root] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (fun a ↦ C.rootSystem.root a)
        (p := p))
  rw [half, h]
  let t := ∑ a ∈ Finset.univ.filter p, C.rootSystem.root a
  change (1/2 : ℂ) • t - t = -((1/2 : ℂ) • t)
  module

variable (T : C.h)

/-- Just before and just after a simple crossing the two
nilradicals differ only in the corresponding one-dimensional space. -/
theorem crossing_nilradicals (ht : Function.Injective (fun j ↦ crossing C j T)) (i : Pos C)
    {θ : g ≃ₗ⁅ℂ⁆ g} (R : RootPair C i θ) :
    let S := earlier (fun j ↦ crossing C j T) i
    let n := positive C (point C T ((fun j ↦ crossing C j T) i))
    nil C S = n ⊔ Submodule.span ℂ {R.E} ∧
    nil C (insert i S) = n ⊔ Submodule.span ℂ {-R.F} := by
  intro S n
  have h (j : Pos C) (hj : j ≠ i) : 0 < (signed C S j (point C T ((fun j ↦ crossing C j T) i))).re := by
    have hne : (fun j ↦ crossing C j T) j ≠ (fun j ↦ crossing C j T) i := fun he ↦ hj (ht he)
    rcases lt_or_gt_of_ne hne with h | h
    · have hm : j ∈ S := (earlier_iff _ _ _).mpr h
      rw [signed, if_pos hm, root_after_wall]
      exact h
    · have hm : j ∉ S := fun e ↦ (not_lt.mpr h.le) ((earlier_iff _ _ _).mp e)
      rw [signed, if_neg hm, root_before_wall]
      exact h
  have h' (j : Pos C) (hj : j ≠ i) :
      0 < (signed C (insert i S) j (point C T ((fun j ↦ crossing C j T) i))).re := by
    simpa only [signed, Finset.mem_insert, hj, false_or] using h j hj
  have hi : i ∉ S := by simp [S, earlier]
  constructor
  · rw [nil_split C S _ i (root_on_wall C i T) h, signed, if_neg hi, R.positive_span]
  · rw [nil_split C (insert i S) _ i (root_on_wall C i T) h', signed,
      if_pos (Finset.mem_insert_self _ _), R.negative_span]

end ClassicalFPP.OrdinaryInduction.Angular
