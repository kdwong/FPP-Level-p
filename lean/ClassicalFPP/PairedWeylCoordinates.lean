import SharedGK.Modules.Basic
import ClassicalFPP.PairedRowCoroots

/-! Coordinates under the Weyl group of type D, with multiplicities. -/
noncomputable section
open Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix

variable {I J V N : Type*} [Fintype I] [DecidableEq I]
  [Finite J] [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]
  (R : RootPairing J ℂ V N) [R.IsRootSystem] (e : Basis I ℂ V)
  (he : Set.range R.root = compactRowCoordinateRoots (Fin 0) e)

include he in
theorem typeD_reflection_coordinates (α : J) (x : V) :
    ∃ σ : Equiv.Perm I, ∀ k, e.repr (R.reflection α x) k = e.repr x (σ k) ∨
      e.repr (R.reflection α x) k = -e.repr x (σ k) := by
  let _ := R.indexNeg
  have hm : R.root α ∈ compactRowCoordinateRoots (Fin 0) e := he ▸ Set.mem_range_self α
  rcases hm.2 with ⟨⟨i⟩,_⟩|⟨i,j,hij,hα⟩
  · exact Fin.elim0 i
  refine ⟨Equiv.swap i j,?_⟩
  have hsum (β : J) (hb : R.root β = e i + e j) :
      ∀ k, e.repr (R.reflection β x) k = e.repr x (Equiv.swap i j k) ∨
        e.repr (R.reflection β x) k = -e.repr x (Equiv.swap i j k) := by
    intro k
    rw [R.reflection_apply,complex_orthogonal_sum_corootFunctional R (Fin 0) e he β i j hij hb,hb]
    rcases eq_or_ne k i with rfl|hki
    · right; simp [Basis.coord_apply,hij,hij.symm] <;> ring
    rcases eq_or_ne k j with rfl|hkj
    · right; simp [Basis.coord_apply,hij,hij.symm] <;> ring
    left
    simp [hki,hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]
  rcases hα with hα|hα|hα
  · intro k
    left
    rw [R.reflection_apply,
      complex_orthogonal_difference_corootFunctional R (Fin 0) e he α i j hij hα,hα]
    rcases eq_or_ne k i with rfl|hki
    · simp [Basis.coord_apply,hij,hij.symm] <;> ring
    rcases eq_or_ne k j with rfl|hkj
    · simp [Basis.coord_apply,hij,hij.symm] <;> ring
    simp [hki,hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]
  · exact hsum α hα
  have hn : R.root (-α) = -R.root α := R.root_eq_neg_iff.mpr rfl
  have hc : R.coroot' (-α) x = -R.coroot' α x := by
    change R.toLinearMap x (R.coroot (-α)) = -R.toLinearMap x (R.coroot α)
    rw [show R.coroot (-α) = -R.coroot α from R.coroot_eq_neg_iff.mpr rfl,map_neg]
  have hr : R.reflection (-α) x = R.reflection α x := by
    rw [R.reflection_apply,R.reflection_apply,hn,hc,neg_smul,smul_neg,neg_neg]
  rw [← hr]
  exact hsum (-α) (by rw [hn,hα,neg_neg])

include he in
/-- A Weyl conjugacy gives a permutation of the actual coordinates
up to signs, including repeated entries and zeros. -/
theorem typeD_weyl_coordinates (w : R.weylGroup) (x : V) :
    ∃ σ : Equiv.Perm I, ∀ k, e.repr (w • x) k = e.repr x (σ k) ∨
      e.repr (w • x) k = -e.repr x (σ k) := by
  revert x
  obtain ⟨w,hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem i => exact typeD_reflection_coordinates R e he i
  | one => exact fun _ ↦ ⟨Equiv.refl _,fun _ ↦ Or.inl rfl⟩
  | mul g h hg hh ihg ihh =>
    intro x
    rw [← Submonoid.mk_mul_mk _ _ _ hg hh,mul_smul]
    obtain ⟨σ,hσ⟩ := ihg ((⟨h,hh⟩ : R.weylGroup) • x)
    obtain ⟨τ,hτ⟩ := ihh x
    refine ⟨σ.trans τ,fun k ↦ ?_⟩
    rcases hσ k with h₁|h₁ <;> rcases hτ (σ k) with h₂|h₂ <;>
      simp only [Equiv.trans_apply,h₁,h₂,neg_neg] <;> simp

end ClassicalFPP.SectionSix
