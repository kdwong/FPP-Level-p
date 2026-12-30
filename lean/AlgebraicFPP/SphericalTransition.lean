import ClassicalFPP.SectionNineCanonicalOperators

/-! The formula on a traceless diagonal follows from the action on constants
and on the fixed hyperplane. No surjectivity of the reciprocity map is needed. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

variable {n : ℕ} {d x : ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A rank-one comparison of two coefficient maps with values in
an arbitrary common space. -/
theorem spherical_transition (hd : 0 < d) (hx : 0 ≤ x) (i : Fin n)
    (f g : Diagonal n →ₗ[ℝ] V)
    (hfix : ∀ y : Diagonal n, y.val i.castSucc = y.val i.succ → f y = g y)
    (hdiff : f ((d+x) • coroot i) = g ((d-x) • coroot i))
    (v : Diagonal n) :
    f v = g ((SphericalOperators.canonical n hd).simple i x v) := by
  let s := reflection i
  let A := (SphericalOperators.canonical n hd).simple i x
  have h₁ : f (v + s v) = (g.comp A) (v + s v) := by
    have hp : s (v + s v) = v + s v := by
      rw [map_add,show s (s v) = v from reflection_sq i v]
      exact add_comm _ _
    have he : (v + s v).val i.castSucc = (v + s v).val i.succ := by
      have h := congrFun (congrArg Subtype.val hp) i.castSucc
      change (v + s v).val (adjacent i i.castSucc) = (v + s v).val i.castSucc at h
      simpa only [adjacent,Equiv.swap_apply_left] using h.symm
    rw [LinearMap.comp_apply,show A (v + s v) = v + s v from
      (SphericalOperators.canonical n hd).fixed i x hx _ he]
    exact hfix _ he
  have hc : f (coroot i) = (g.comp A) (coroot i) := by
    apply smul_right_injective V (add_pos_of_pos_of_nonneg hd hx).ne'
    change (d+x) • f (coroot i) = (d+x) • (g.comp A) (coroot i)
    rw [← map_smul,← map_smul,hdiff,LinearMap.comp_apply]
    exact congrArg g ((SphericalOperators.canonical n hd).differential i x hx).symm
  have h₂ : f (v - s v) = (g.comp A) (v - s v) := by
    have hm : s (v - s v) = -(v - s v) := by
      rw [map_sub,show s (s v) = v from reflection_sq i v,neg_sub]
    rw [anti_eq_coroot i _ hm,map_smul,map_smul,hc]
  have he := congrArg₂ (· + ·) h₁ h₂
  rw [← map_add,← map_add,add_add_sub_cancel,← two_smul ℝ,map_smul,map_smul] at he
  exact smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0) he

end ClassicalFPP.SectionNine
