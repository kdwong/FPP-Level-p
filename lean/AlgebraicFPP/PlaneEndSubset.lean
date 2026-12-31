import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenDetection

/-! The compact block in the odd row at a specified end. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneEnd

variable {I : Type} [Fintype I] {r : ℕ} (e : PairedAxes r I) (i : Fin r)

def endAxes : Finset I :=
  insert (e (i,false)) (insert (e (i,true)) (Finset.univ \ Finset.univ.map e))

theorem left_mem : e (i,false) ∈ endAxes e i := by simp [endAxes]
theorem right_mem : e (i,true) ∈ endAxes e i := by simp [endAxes]

theorem endAxes_spec {t : I} :
    t ∈ endAxes e i ↔ ∀ k, k ≠ i → ∀ a, e (k,a) ≠ t := by
  constructor
  · intro ht k hn a ha
    subst t
    simp [endAxes,hn] at ht
  intro h
  by_cases hm : t ∈ Finset.univ.map e
  · obtain ⟨⟨k,a⟩,_,rfl⟩ := Finset.mem_map.mp hm
    have : k = i := by by_contra he; exact h k he a rfl
    subst k
    cases a
    · exact left_mem e i
    exact right_mem e i
  simp [endAxes,hm]

theorem endAxes_card {b : ℕ} (h : Fintype.card I + 1 = 2*r+2*b) :
    (endAxes e i).card = 2*b+1 := by
  let E := Finset.univ.map e
  have hc : E.card = 2*r := by
    simp [E,Fintype.card_prod,mul_comm]
  have hn (q : Bool) : e (i,q) ∈ E := Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have hlt := Finset.card_le_univ E
  rw [endAxes,Finset.card_insert_of_notMem (by simp [hn false,E] : e (i,false) ∉
    insert (e (i,true)) (Finset.univ \ E)),Finset.card_insert_of_notMem
      (by simp [hn true] : e (i,true) ∉ Finset.univ \ E),Finset.card_sdiff_of_subset
      (Finset.subset_univ E),Finset.card_univ]
  omega

#print axioms endAxes_card
end PlaneEnd
end ClassicalFPP.SectionSeven
