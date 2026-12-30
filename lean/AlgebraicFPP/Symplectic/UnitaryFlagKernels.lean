import AlgebraicFPP.Symplectic.UnitaryFlagCoordinates

/-! Identification of the compact Levi and Cartan ideals of the dual datum. -/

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


theorem flag_block_forward (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q) :
    C.blockCompactIdeal d ≤ Ideal.comap
      C.flagCoordinates.toBialgHom.toAlgHom.toRingHom (C.blockCompactIdeal d.dual) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,j,hij,rfl⟩
  change C.flagCoordinates (C.compactCoordinateMatrix i j) ∈ C.blockCompactIdeal d.dual
  rw [C.flagCoordinates_entry]
  refine Ideal.subset_span ⟨π i,π j,?_,rfl⟩
  rw [reverseRows_block,reverseRows_block]
  exact Fin.rev_injective.ne hij

theorem flag_block_backward (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q) :
    C.blockCompactIdeal d.dual ≤ Ideal.comap
      C.flagCoordinates.toBialgHom.toAlgHom.toRingHom (C.blockCompactIdeal d) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,j,hij,rfl⟩
  change C.flagCoordinates (C.compactCoordinateMatrix i j) ∈ C.blockCompactIdeal d
  rw [C.flagCoordinates_entry]
  refine Ideal.subset_span ⟨π i,π j,?_,rfl⟩
  intro e
  apply hij
  have h := congrArg Fin.rev e
  rwa [← reverseRows_block,← reverseRows_block,reverseRows_twice,reverseRows_twice] at h

namespace BlockInductionCoordinates

theorem dualRestriction_kernel : RingHom.ker Q.dualRestriction.toAlgHom.toRingHom =
    C.blockCompactIdeal d.dual := by
  apply le_antisymm
  · intro x hx
    have hy : C.flagCoordinates x ∈ C.blockCompactIdeal d := by
      rw [← Q.restriction_kernel]
      exact hx
    have hz : C.flagCoordinates (C.flagCoordinates x) ∈ C.blockCompactIdeal d.dual :=
      C.flag_block_forward d hy
    rwa [C.flagCoordinates_involutive x] at hz
  intro x hx
  have hy : C.flagCoordinates x ∈ C.blockCompactIdeal d := C.flag_block_backward d hx
  rw [← Q.restriction_kernel] at hy
  exact hy

private theorem flag_split_forward : C.splitCompactIdeal d Q.splitBasis ≤
    Ideal.comap C.flagCoordinates.toBialgHom.toAlgHom.toRingHom (C.splitCompactIdeal d.dual Q.dualBasis) := by
  refine sup_le (le_trans (C.flag_block_forward d) (Ideal.comap_mono le_sup_left))
    (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,j,hij,rfl⟩
  change C.flagCoordinates (C.splitCompactMatrix Q.splitBasis i j) ∈
    C.splitCompactIdeal d.dual Q.dualBasis
  rw [← Q.flagCoordinates_split,C.flagCoordinates_involutive]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨i,j,hij,rfl⟩)

private theorem flag_split_backward : C.splitCompactIdeal d.dual Q.dualBasis ≤
    Ideal.comap C.flagCoordinates.toBialgHom.toAlgHom.toRingHom (C.splitCompactIdeal d Q.splitBasis) := by
  refine sup_le (le_trans (C.flag_block_backward d) (Ideal.comap_mono le_sup_left))
    (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,j,hij,rfl⟩
  change C.flagCoordinates (C.splitCompactMatrix Q.dualBasis i j) ∈
    C.splitCompactIdeal d Q.splitBasis
  rw [Q.flagCoordinates_split]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨i,j,hij,rfl⟩)

theorem dualCartan_kernel :
    RingHom.ker (Q.cartanRestriction.comp Q.dualRestriction).toAlgHom.toRingHom =
      C.splitCompactIdeal d.dual Q.dualBasis := by
  apply le_antisymm
  · intro x hx
    have hy : C.flagCoordinates x ∈ C.splitCompactIdeal d Q.splitBasis := by
      rw [← Q.cartanRestriction_kernel]
      exact hx
    have hz : C.flagCoordinates (C.flagCoordinates x) ∈ C.splitCompactIdeal d.dual Q.dualBasis :=
      Q.flag_split_forward hy
    rwa [C.flagCoordinates_involutive x] at hz
  intro x hx
  have hy : C.flagCoordinates x ∈ C.splitCompactIdeal d Q.splitBasis := Q.flag_split_backward hx
  rw [← Q.cartanRestriction_kernel] at hy
  exact hy

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
