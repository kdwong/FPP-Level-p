import ClassicalFPP.SectionTenCover

/-! Sections 6 and 7. The two actions of the central kernel
of a double covering on a simple algebraic module. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionTen

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}

/-- A central involution operates by a single sign, even on
infinite-dimensional simple objects of the joint category. -/
theorem Central.involution {z : L} (c : Central J z) (hz : z * z = 1)
    (X : GK.{0} J) [Simple X] :
    (∀ v, X.compactAction z v = v) ∨ (∀ v, X.compactAction z v = -v) := by
  let u : X ⟶ X := c.action.app X
  have hsq : u ≫ u = 𝟙 X := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    change X.compactAction z (X.compactAction z v) = v
    rw [← Module.End.mul_apply, ← map_mul, hz, map_one]
    rfl
  by_cases h : u = 𝟙 X
  · exact .inl ((c.action_eq_id X).mp h)
  have := epi_of_nonzero_to_simple (sub_ne_zero.mpr h)
  have hsum : u + 𝟙 X = 0 := by
    apply (cancel_epi (u - 𝟙 X)).mp
    rw [Preadditive.sub_comp, Preadditive.comp_add, hsq, Category.comp_id,
      Category.id_comp, comp_zero, add_comm, sub_self]
  have hneg := eq_neg_of_add_eq_zero_left hsum
  exact .inr fun v ↦ LinearMap.congr_fun (congrArg GK.linear hneg) v

/-- For a double cover the nongenuine alternative is exactly
triviality on the kernel. The order of the generator follows from
the description of the fibre over the identity. -/
theorem CentralQuotient.double_cover {r : J.CompactMap H} (q : CentralQuotient r)
    (z : r.hom.ker) (hz : ∀ y : r.hom.ker, y = 1 ∨ y = z)
    (X : GK.{0} J) [Simple X] :
    TrivialOnKernel r X ∨ (∀ v, X.compactAction z.val v = -v) := by
  have hz₂ : z * z = 1 := by
    rcases hz (z * z) with h|h
    · exact h
    have he : z = 1 := mul_left_cancel (h.trans (mul_one z).symm)
    simp [he]
  rcases (q.central_action z).involution (congrArg Subtype.val hz₂) X with h|h
  · left
    intro y v
    rcases hz y with rfl|rfl
    · change X.compactAction 1 v = v
      rw [map_one]
      rfl
    exact h v
  exact .inr h

end ClassicalFPP.SectionTen
