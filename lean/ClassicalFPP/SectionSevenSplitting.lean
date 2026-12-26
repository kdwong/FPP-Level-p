import ClassicalFPP.SectionSevenOrientation

/-! Inequivalence in Lemma 7.5. An intertwiner between the two
orientation spaces extends, after reflection, to the whole group. -/

noncomputable section
open Representation
open scoped Classical MonoidAlgebra
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSeven
namespace Reflection

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {χ : G →* ℤˣ} {r : G}
    (R : Reflection χ r) {U W : Subrepresentation (ρ.comp χ.ker.subtype)}

/-- Symmetrisation over the two components. -/
def symmetrize (ρ : Representation ℂ G V) (r : G) (f : Module.End ℂ V) :=
  f + (ρ r).comp (f.comp (ρ r))

include R in
theorem symmetrize_commutes (f : Module.End ℂ V)
    (hf : ∀ g, χ g = 1 → ∀ x, f (ρ g x) = ρ g (f x)) (g : G) (x : V) :
    symmetrize ρ r f (ρ g x) = ρ g (symmetrize ρ r f x) := by
  have even (h : G) (hh : χ h = 1) (y) :
      symmetrize ρ r f (ρ h y) = ρ h (symmetrize ρ r f y) := by
    simp only [symmetrize, LinearMap.add_apply, LinearMap.comp_apply, hf h hh, map_add]
    rw [R.commute ρ h (f _), ← hf _ (R.conj hh)]
    simp only [map_mul, Module.End.mul_apply, R.twice]
  rcases Int.units_eq_one_or (χ g) with hg | hg
  · exact even g hg x
  have flip : symmetrize ρ r f (ρ r x) = ρ r (symmetrize ρ r f x) := by
    simp only [symmetrize, LinearMap.add_apply, LinearMap.comp_apply, R.twice, map_add]
    exact add_comm _ _
  have h := even (g * r) (by rw [map_mul, hg, R.sign, Int.units_mul_self]) (ρ r x)
  rw [flip] at h
  simpa only [map_mul, Module.End.mul_apply, R.twice] using h

/-- A finite nonzero characteristic subspace suffices for the scalar
endomorphism theorem, e.g. one finite nonzero compact isotypic space. -/
def FiniteType (ρ : Representation ℂ G V) : Prop :=
  ∃ E : Submodule ℂ ρ.asModule, FiniteDimensional ℂ E ∧ E ≠ ⊥ ∧
    ∀ f : Module.End ℂ[G] ρ.asModule, ∀ v ∈ E, f v ∈ E

/-- Extend an intertwiner by zero on the complementary summand. -/
theorem extension (hc : IsCompl U.toSubmodule W.toSubmodule)
    (f : U.toRepresentation.IntertwiningMap W.toRepresentation) :
    ∃ F : Module.End ℂ V, (∀ u : U.toSubmodule, F u.val = (f u).val) ∧
      (∀ x ∈ W.toSubmodule, F x = 0) ∧
      (∀ g, χ g = 1 → ∀ x, F (ρ g x) = ρ g (F x)) := by
  let p := U.toSubmodule.projectionOnto W.toSubmodule hc
  let F := W.toSubmodule.subtype.comp (f.toLinearMap.comp p)
  have left (x : U.toSubmodule) : F x.val = (f x).val := by
    change (f (p x.val)).val = _
    rw [show p x.val = x from Submodule.projectionOnto_apply_left hc x]
  have right (x) (hx : x ∈ W.toSubmodule) : F x = 0 := by
    change (f (p x)).val = _
    rw [show p x = 0 from Submodule.projectionOnto_apply_of_mem_right hc hx, map_zero]
    rfl
  have equiv (g) (hg : χ g = 1) (x) : F (ρ g x) = ρ g (F x) := by
    obtain ⟨u, v, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hc x
    let a : χ.ker := ⟨g, hg⟩
    have le : F (ρ g u.val) = ρ g (F u.val) := by
      rw [left u]
      exact (left (U.toRepresentation a u)).trans
        (congrArg Subtype.val (f.isIntertwining _ _ a u))
    have hv : ρ g v.val ∈ W.toSubmodule := W.apply_mem_toSubmodule a v.property
    rw [map_add, map_add, le, right _ hv,
      map_add F, right _ v.property, add_zero, add_zero]
  exact ⟨F, left, right, equiv⟩

variable [IsIrreducible ρ]

include R in
theorem inequivalent (hadm : FiniteType ρ)
    (hc : IsCompl U.toSubmodule W.toSubmodule)
    (swap : ∀ v ∈ U.toSubmodule, ρ r v ∈ W.toSubmodule)
    (f : U.toRepresentation.IntertwiningMap W.toRepresentation) : f = 0 := by
  obtain ⟨F, left, right, equiv⟩ := extension hc f
  let T : ρ.IntertwiningMap ρ :=
    ⟨symmetrize ρ r F, fun g ↦ LinearMap.ext (R.symmetrize_commutes F equiv g)⟩
  obtain ⟨E, hE, hn, hst⟩ := hadm
  let _ := hE
  obtain ⟨a, ha⟩ := endomorphism_scalar_of_finite_stable_subspace E hn hst
    (IntertwiningMap.equivLinearMapAsModule ρ ρ T)
  ext u
  have eq : F u.val + ρ r (F (ρ r u.val)) = a • u.val := ha u.val
  rw [left, right _ (swap _ u.property), map_zero, add_zero] at eq
  have hm : (f u).val ∈ U.toSubmodule := eq.symm ▸ U.toSubmodule.smul_mem _ u.property
  exact Submodule.disjoint_def.mp hc.disjoint _ hm (f u).property

include R in
/-- Restriction to the kernel splits as the direct sum of two
inequivalent irreducible summands. No semisimplicity of the restriction
or finite length assumption is necessary. -/
theorem splitting (hadm : FiniteType ρ)
    (hU : U ≠ ⊥) (hW : W ≠ ⊥) (dis : Disjoint U.toSubmodule W.toSubmodule)
    (swap : ∀ v ∈ U.toSubmodule, ρ r v ∈ W.toSubmodule)
    (back : ∀ v ∈ W.toSubmodule, ρ r v ∈ U.toSubmodule) :
    IsCompl U.toSubmodule W.toSubmodule ∧
      IsIrreducible U.toRepresentation ∧ IsIrreducible W.toRepresentation ∧
      (∀ f : U.toRepresentation.IntertwiningMap W.toRepresentation, f = 0) ∧
      (∀ f : W.toRepresentation.IntertwiningMap U.toRepresentation, f = 0) := by
  have c := R.complementary hU dis swap
  exact ⟨c, R.irreducible hU dis swap, R.irreducible hW dis.symm back,
    R.inequivalent hadm c swap, R.inequivalent hadm c.symm back⟩

end Reflection
end ClassicalFPP.SectionSeven
