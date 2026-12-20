import ClassicalFPP.SectionFiveQuaternionicOrdinaryRegularCoordinates

/-! The explicit inverse and coordinate formula for the actual defining line coefficient. -/

noncomputable section
open LieAlgebra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ) (i : Fin s) (hi : d i ≠ 0)
  (hreg : Function.Injective (fun j ↦ d j ^ 2))
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "E" => quaternionicResidualOrdinaryFibreCoordinates s m d i hi hreg
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)

/-- The inverse coordinate map is the explicit paired defining eigenvector. -/
theorem quaternionicResidualOrdinaryFibreCoordinates_symm_val (z : ℂ × ℂ) :
    ((E).symm z).val = quaternionicResidualSplitVector s m i z := rfl

/-- The defining coordinates are the two original positive quaternionic-line entries. -/
theorem quaternionicResidualOrdinaryFibreCoordinates_apply (v : (U).V) :
    (E) v = (v.val (.inl (.inl (i.castAdd m))), v.val (.inr (.inl (i.castAdd m)))) := by
  have he : ((E).symm ((E) v)).val = v.val :=
    congrArg (fun w : (U).V ↦ w.val) ((E).symm_apply_apply v)
  rw [quaternionicResidualOrdinaryFibreCoordinates_symm_val] at he
  apply Prod.ext
  · simpa only [quaternionicResidualSplitVector, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Pi.single_eq_same] using
      congrArg (fun w : Idx → ℂ ↦ w (.inl (.inl (i.castAdd m)))) he
  · simpa only [quaternionicResidualSplitVector, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inr, Sum.elim_inl, Pi.single_eq_same] using
      congrArg (fun w : Idx → ℂ ↦ w (.inr (.inl (i.castAdd m)))) he

end ClassicalFPP.SectionFive
