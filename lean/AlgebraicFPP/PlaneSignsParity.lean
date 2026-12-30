import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneReflection
import ClassicalFPP.SectionNineSigns

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.TypeBD.Matrices
open Finset
variable {m : ℕ}

/-- The independent orientation choices of the real planes before passage
to the compact group of total determinant one. -/
abbrev PlaneSigns (n : ℕ) := {s : Fin n → ℂ // ∀ i, s i * s i = 1}

namespace PlaneSigns

theorem switch_product (s : Fin (m+1) → ℂ) :
    ∏ i, lastSign s i = - ∏ i, s i := by
  have hs : ∏ i ∈ univ.erase (Fin.last m), lastSign s i =
      ∏ i ∈ univ.erase (Fin.last m), s i := by
    refine prod_congr rfl fun i hi ↦ ?_
    simp [lastSign_apply,(mem_erase.mp hi).1]
  rw [← mul_prod_erase univ (lastSign s) (mem_univ (Fin.last m)),
    ← mul_prod_erase univ s (mem_univ (Fin.last m)), hs]
  simp [lastSign_apply]

theorem switch_square (s : PlaneSigns (m+1)) (i : Fin (m+1)) :
    lastSign s.val i * lastSign s.val i = 1 := by
  rw [lastSign_apply]
  split <;> simp only [neg_mul_neg, s.property i]

def sector (b : Bool) (s : Signs (m+1)) : PlaneSigns (m+1) :=
  if b then ⟨lastSign s.val, switch_square ⟨s.val,s.property.1⟩⟩
  else ⟨s.val,s.property.1⟩

theorem sector_injective (b : Bool) : Function.Injective (sector (m := m) b) := by
  intro s t e
  apply Subtype.ext
  cases b
  · exact congrArg (fun t : PlaneSigns (m+1) ↦ t.val) e
  · exact lastSign.injective (congrArg (fun t : PlaneSigns (m+1) ↦ t.val) e)

theorem sector_product (b : Bool) (s : Signs (m+1)) :
    ∏ i, (sector b s).val i = if b then -1 else 1 := by
  cases b
  · exact s.property.2
  · change ∏ i, lastSign s.val i = -1
    rw [switch_product, s.property.2]

theorem in_sector (b : Bool) (s : PlaneSigns (m+1)) :
    s ∈ Set.range (sector b) ↔ ∏ i, s.val i = if b then -1 else 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact sector_product b t
  intro h
  cases b
  · exact ⟨⟨s.val,s.property,h⟩,rfl⟩
  · change ∏ i, s.val i = -1 at h
    refine ⟨⟨lastSign s.val,switch_square s,by rw [switch_product,h,neg_neg]⟩,?_⟩
    apply Subtype.ext
    funext i
    change lastSign (lastSign s.val) i = s.val i
    rw [lastSign_apply,lastSign_apply]
    split <;> simp

theorem product_alternative {n : ℕ} (s : PlaneSigns n) :
    (∏ i, s.val i) = 1 ∨ (∏ i, s.val i) = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq, ← prod_mul_distrib]
  simp only [s.property,prod_const_one]

end PlaneSigns

end ClassicalFPP.SectionNine.TypeBD.Matrices
