import ClassicalFPP.SectionNineDirections

/-! Pairing the negative signs of a diagonal element with determinant one. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine


namespace TypeBD.Matrices

/-- The signs of the plane orientations with product one. -/
abbrev Signs (n : ℕ) := {s : Fin n → ℂ // (∀ i, s i * s i = 1) ∧ ∏ i, s i = 1}

namespace Signs
variable {n : ℕ}
open Finset

def negatives (s : Signs n) := univ.filter fun k ↦ s.val k ≠ 1

theorem reduce (s : Signs n) (h : ¬ ∀ k, s.val k = 1) :
    ∃ (t : Signs n) (a b : Fin n), a ≠ b ∧ (negatives t).card < (negatives s).card ∧
      ∀ k, s.val k = t.val k - (t.val a + t.val b) *
        ((if k = a then 1 else 0) + if k = b then 1 else 0) := by
  obtain ⟨a,ha⟩ := not_forall.mp h
  obtain ⟨b,hab,hb⟩ : ∃ b, a ≠ b ∧ s.val b ≠ 1 := by
    by_contra! h₁
    have e := Finset.prod_eq_single a (s := univ) (f := s.val)
      (fun i _ hi ↦ h₁ i hi.symm) (by simp)
    exact ha (e.symm.trans s.property.2)
  have ha' := (sq_eq_one_iff.mp (show
    (s.val a) ^ 2 = 1 by rw [sq]; exact s.property.1 a)).resolve_left ha
  have hb' := (sq_eq_one_iff.mp (show
    (s.val b) ^ 2 = 1 by rw [sq]; exact s.property.1 b)).resolve_left hb
  let f : Fin n → ℂ := fun k ↦ if k = a ∨ k = b then 1 else s.val k
  have h₁ : ∀ k, f k * f k = 1 := by
    intro k
    unfold f
    split
    · simp
    exact s.property.1 k
  have h₂ : ∏ k, f k = 1 := by
    have hh : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm,mem_univ b⟩
    have he : ∏ k ∈ (univ.erase a).erase b, f k = ∏ k ∈ (univ.erase a).erase b, s.val k := by
      refine prod_congr rfl fun k hk ↦ ?_
      simp only [mem_erase] at hk
      obtain ⟨hkb,hka,_⟩ := hk
      simp [f,hka,hkb]
    rw [← s.property.2,← mul_prod_erase univ f (mem_univ a),
      ← mul_prod_erase univ s.val (mem_univ a),← mul_prod_erase _ f hh,
      ← mul_prod_erase _ s.val hh,he,ha',hb']
    simp [f]
  let t : Signs n := ⟨f,h₁,h₂⟩
  refine ⟨t,a,b,hab,card_lt_card ?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro k hk
      have hne : f k ≠ 1 := (mem_filter.mp hk).2
      refine mem_filter.mpr ⟨mem_univ _,fun e ↦ hne ?_⟩
      simp [f,e]
    intro he
    have ht : a ∈ negatives t := he (show a ∈ negatives s from by simp [negatives,ha])
    simpa [negatives,t,f] using ht
  intro k
  by_cases hka : k = a
  · subst k; simp [t,f,ha',hab] <;> ring
  by_cases hkb : k = b
  · subst k; simp [t,f,hb',hab.symm] <;> ring
  simp [t,f,hka,hkb]

end Signs
end TypeBD.Matrices
end ClassicalFPP.SectionNine
