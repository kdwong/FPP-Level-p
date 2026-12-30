import SharedGK.Modules.Basic

/-! The spectral obstruction at the last zero split exponent. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySingular
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (H : Module.End ℂ V) (f : V →ₗ[ℂ] ℂ) (c : ℂ)

/-- The span of the eigenvectors of $H$ whose evaluation vanishes
unless the eigenvalue is $c+n$ for some nonnegative integer $n$. -/
def upperSpace : Submodule ℂ V :=
  Submodule.span ℂ {v : V | ∃ a : ℂ, H v = a • v ∧
    (f v ≠ 0 → ∃ n : ℕ, a = c + n)}

variable {H f c} {v : V}

theorem base_mem (h : H v = c • v) : v ∈ upperSpace H f c :=
  Submodule.subset_span ⟨c,h,fun _ ↦ ⟨0,by simp⟩⟩

/-- An eigenvector of the adjacent lower weight in this span has
zero evaluation, by independence of eigenspaces. -/
theorem lower_vanishes (h : v ∈ upperSpace H f c) (he : H v = (c-1) • v) :
    f v = 0 := by
  let S := H.eigenspace (c-1)
  let T := ⨆ a ∈ {z : ℂ | z ≠ c-1}, H.eigenspace a
  have hd : Disjoint S T :=
    H.eigenspaces_iSupIndep.disjoint_biSup (show c-1 ∉ {z : ℂ | z ≠ c-1} by simp)
  have hs : upperSpace H f c ≤ (S ⊓ LinearMap.ker f) ⊔ T := by
    apply Submodule.span_le.mpr
    rintro u ⟨a,ha,hf⟩
    have hu := Module.End.mem_eigenspace_iff.mpr ha
    by_cases e : a = c-1
    · subst a
      apply Submodule.mem_sup_left
      refine ⟨hu,LinearMap.mem_ker.mpr ?_⟩
      by_contra hn
      obtain ⟨n,hn'⟩ := hf hn
      rw [sub_eq_add_neg] at hn'
      have h' : (-1 : ℂ) = n := add_left_cancel hn'
      have ht := congrArg Complex.re h'
      simp only [Complex.neg_re,Complex.one_re,Complex.natCast_re] at ht
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply Submodule.mem_sup_right
    exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem e hu)
  obtain ⟨u,⟨hu,hu'⟩,w,hw,hw'⟩ := Submodule.mem_sup.mp (hs h)
  have hwS : w ∈ S := by
    have e := S.sub_mem (show v ∈ S from Module.End.mem_eigenspace_iff.mpr he) hu
    rwa [← hw',add_sub_cancel_left] at e
  have hz : w = 0 := (Submodule.disjoint_def.mp hd) w hwS hw
  rw [← hw',hz,add_zero]
  exact LinearMap.mem_ker.mp hu'

end UnitarySingular

end ClassicalFPP
