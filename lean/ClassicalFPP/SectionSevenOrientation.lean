import ClassicalFPP.SectionFiveCompactAtoms
import ClassicalFPP.FiniteIsotypicSchur
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.Perm.Sign

/-! Lemma 7.5. The two orientation spaces in a restriction of index two.
The argument allows infinite-dimensional representations. -/

noncomputable section
open Representation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSeven

section Parity

variable {ι : Type*} [Fintype ι]

/-- A minus orientation contributes -1. -/
def parity (s : ι → ℤˣ) : ℤˣ := ∏ i, s i

theorem parity_permute (s : ι → ℤˣ) (e : Equiv.Perm ι) : parity (s ∘ e) = parity s :=
  Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

theorem parity_product (s t : ι → ℤˣ) : parity (s * t) = parity s * parity t := by
  simp only [parity, Pi.mul_apply, Finset.prod_mul_distrib]

theorem parity_preserved (s t : ι → ℤˣ) (h : parity t = 1) (e : Equiv.Perm ι) :
    parity ((s * t) ∘ e) = parity s := by rw [parity_permute, parity_product, h, mul_one]

/-- Permuting any number of two-dimensional planes has determinant one. -/
theorem planePermutation_sign [DecidableEq ι] (e : Equiv.Perm ι) :
    Equiv.Perm.sign (Equiv.prodCongrRight (fun _ : Fin 2 ↦ e)) = 1 := by
  rw [Equiv.Perm.sign_prodCongrRight]
  simp

end Parity

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {χ : G →* ℤˣ} {r : G}

/-- An orientation reversing involution. For products χ is the product
of the determinant signs. -/
structure Reflection (χ : G →* ℤˣ) (r : G) : Prop where
  square : r * r = 1
  sign : χ r = -1

namespace Reflection

variable (R : Reflection χ r)

include R in
theorem twice (ρ : Representation ℂ G V) (v : V) : ρ r (ρ r v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, R.square, map_one, Module.End.one_apply]

include R in
theorem conj {g : G} (hg : χ g = 1) : χ (r * g * r) = 1 := by
  rw [map_mul, map_mul, hg, mul_one, R.sign, Int.units_mul_self]

include R in
theorem commute (ρ : Representation ℂ G V) (g : G) (x : V) :
    ρ g (ρ r x) = ρ r (ρ (r * g * r) x) := by
  simp only [map_mul, Module.End.mul_apply, R.twice]

variable {U W : Subrepresentation (ρ.comp χ.ker.subtype)}

include R in
/-- Adjoining the translate by the other component gives a full
compact subrepresentation, even for reducible compact actions. -/
theorem orbit (S : Subrepresentation (ρ.comp χ.ker.subtype)) :
    ∃ B : Subrepresentation ρ, B.toSubmodule = S.toSubmodule ⊔ S.toSubmodule.map (ρ r) := by
  let T := S.toSubmodule ⊔ S.toSubmodule.map (ρ r)
  have keep {g : G} (hg : χ g = 1) {x} (hx : x ∈ S.toSubmodule) : ρ g x ∈ S.toSubmodule :=
    S.apply_mem_toSubmodule ⟨g, hg⟩ hx
  have pos {g : G} (hg : χ g = 1) {x} (hx : x ∈ T) : ρ g x ∈ T := by
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, R.commute ρ g v]
    exact Submodule.mem_sup.mpr ⟨_, keep hg hu, _, ⟨_, keep (R.conj hg) hv, rfl⟩, rfl⟩
  have flip {x} (hx : x ∈ T) : ρ r x ∈ T := by
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, R.twice, add_comm]
    exact Submodule.mem_sup.mpr ⟨_, hv, _, ⟨u, hu, rfl⟩, rfl⟩
  let B : Subrepresentation ρ := ⟨T, by
    intro g x hx
    rcases Int.units_eq_one_or (χ g) with hg | hg
    · exact pos hg hx
    have h := pos (g := g * r) (by rw [map_mul, hg, R.sign, Int.units_mul_self]) (flip hx)
    simpa only [map_mul, Module.End.mul_apply, R.twice] using h⟩
  exact ⟨B, rfl⟩

variable [IsIrreducible ρ]

include R in
/-- A nonzero invariant subspace for the kernel and its reflected
translate together span the original irreducible representation. -/
theorem span (S : Subrepresentation (ρ.comp χ.ker.subtype)) (hne : S ≠ ⊥) :
    S.toSubmodule ⊔ S.toSubmodule.map (ρ r) = ⊤ := by
  obtain ⟨B, hb⟩ := R.orbit S
  let T := S.toSubmodule ⊔ S.toSubmodule.map (ρ r)
  rw [← hb]
  rcases eq_bot_or_eq_top B with h | h
  · have hb : T = ⊥ := hb.symm.trans (congrArg Subrepresentation.toSubmodule h)
    exact (hne (Subrepresentation.toSubmodule_injective
      (eq_bot_iff.mpr (le_sup_left.trans_eq hb)))).elim
  exact congrArg Subrepresentation.toSubmodule h

include R in
theorem irreducible (hU : U ≠ ⊥) (dis : Disjoint U.toSubmodule W.toSubmodule)
    (swap : ∀ v ∈ U.toSubmodule, ρ r v ∈ W.toSubmodule) :
    IsIrreducible U.toRepresentation := by
  apply (SectionFive.subrepresentation_irreducible_iff_isAtom _ U).mpr
  refine ⟨hU, ?_⟩
  intro S hS
  by_contra hn
  have ht := R.span S hn
  apply hS.not_ge
  intro u hu
  have h : u ∈ S.toSubmodule ⊔ S.toSubmodule.map (ρ r) := by rw [ht]; exact Submodule.mem_top
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
  have hu' : ρ r y ∈ U.toSubmodule := by
    simpa only [add_sub_cancel_left] using U.toSubmodule.sub_mem hu (hS.le hx)
  have hz := Submodule.disjoint_def.mp dis _ hu' (swap _ (hS.le hy))
  rwa [hz, add_zero]

include R in
theorem complementary (hU : U ≠ ⊥) (dis : Disjoint U.toSubmodule W.toSubmodule)
    (swap : ∀ v ∈ U.toSubmodule, ρ r v ∈ W.toSubmodule) :
    IsCompl U.toSubmodule W.toSubmodule := by
  refine ⟨dis, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  conv_lhs => rw [← R.span U hU]
  exact sup_le_sup_left (Submodule.map_le_iff_le_comap.mpr (fun x hx ↦ swap x hx)) _

end Reflection
end ClassicalFPP.SectionSeven
