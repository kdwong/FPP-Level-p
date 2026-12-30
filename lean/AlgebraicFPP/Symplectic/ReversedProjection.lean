import AlgebraicFPP.Symplectic.ReversedEntries
import AlgebraicFPP.Symplectic.SplitBorelReal

/-! The reversed projection and the upper triangular subalgebra of the Levi. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open UnitaryCompactCoordinates
local notation "W" => (flagElement p q : UnitaryMatrixLie p q)
local notation "π" => reverseRows p q


open ABPTV RationalComodule
namespace BlockInductionCoordinates

theorem reversed_projection (x : Q.conjugateAmbient.image Q.parabolic) (i j : Fin (p+q)) :
    C.lie (Q.conjugateAmbient.hom _ _ Q.projection x : g) i j =
      if d.dual.coordinateBlock i = d.dual.coordinateBlock j then C.lie (x : g) i j else 0 := by
  obtain ⟨x,rfl⟩ := (Q.conjugateAmbient.sub Q.parabolic).surjective x
  obtain ⟨i,rfl⟩ := (π).surjective i
  obtain ⟨j,rfl⟩ := (π).surjective j
  rw [Q.conjugateAmbient.hom_apply,Q.conjugateAmbient.sub_val,Q.conjugateAmbient.sub_val,
    Q.reverse_entry,Q.reverse_entry,reverseRows_block,reverseRows_block,
    C.real_entry,C.real_entry,Q.projection_entries]
  by_cases h : d.coordinateBlock i = d.coordinateBlock j
  · rw [if_pos h.symm,if_pos (congrArg Fin.rev h)]
  rw [if_neg (Ne.symm h),if_neg (fun e ↦ h (Fin.rev_injective e)),map_zero,mul_zero,zero_mul,neg_zero]

theorem reversed_split (x : g) :
    (Q.dualBasis⁻¹ : M) * C.lie (Q.conjugateAmbient.lie x) * (Q.dualBasis : M) =
      Q.splitLie (F.conjugation.lie x) := by
  change (Q.dualBasis.val)⁻¹ * C.lie (R.adjointEquiv C.flagPoint (F.conjugation.lie x)) *
    Q.dualBasis.val = _
  rw [C.flag_adjoint,Q.dualBasis_matrix]
  rfl

private theorem real_levi (x : g) (hx : x ∈ Q.levi) : F.conjugation.lie x ∈ Q.levi := by
  rw [Q.levi_entries] at hx ⊢
  intro i j hij
  exact C.real_zero (hx _ _ (Ne.symm hij))

theorem reversed_borel (x : g) : x ∈ Q.conjugateAmbient.image Q.borel ↔
    x ∈ Q.conjugateAmbient.image Q.levi ∧ ∀ i j,
      ((Q.order.trans d.dualSlots.symm) j).2.val < ((Q.order.trans d.dualSlots.symm) i).2.val →
        ((Q.dualBasis⁻¹ : M) * C.lie x * (Q.dualBasis : M)) i j = 0 := by
  obtain ⟨y,rfl⟩ := Q.conjugateAmbient.lie.surjective x
  rw [Q.conjugateAmbient.image_iff,Q.conjugateAmbient.image_iff,Q.reversed_split]
  simp only [Equiv.trans_apply,d.dualSlot_snd]
  refine ⟨fun hy ↦ ⟨Q.borel_le hy,Q.splitLie_upper y hy⟩,?_⟩
  rintro ⟨hl,hu⟩
  have hb := (Q.borel_entries (F.conjugation.lie y)).mpr ⟨Q.real_levi y hl,hu⟩
  exact (Q.borel_entries y).mpr ⟨hl, fun i j hij ↦ by
    have he := Q.splitLie_upper _ hb i j hij
    rw [F.conjugation.involutive] at he
    exact he⟩

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
