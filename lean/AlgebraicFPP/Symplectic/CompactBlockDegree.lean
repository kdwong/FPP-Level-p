import AlgebraicFPP.Symplectic.CompactBlockEntries
import AlgebraicFPP.Symplectic.BlockUpperTangent

/-! The dimension of the compact block nilradical. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable (Q : C.BlockInductionCoordinates d B D)

local notation "e" => (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin (p+q))

theorem compactEntries_surjective (hd : d.IsValid) :
    Function.Surjective Q.compactEntries := by
  rintro ⟨x,y⟩
  obtain ⟨z,hz⟩ := upper_tangent C (strictMatrix d.topBlock x) (strictMatrix d.bottomBlock y)
    (strictMatrix_upper _ hd.2.2.2.2.1 x) (strictMatrix_upper _ hd.2.2.2.2.2.1 y)
  have hr : P.inclusion z ∈ Q.radical := by
    apply (Q.radical_entries _).mpr
    intro i j
    obtain ⟨i,rfl⟩ := (e).surjective i
    obtain ⟨j,rfl⟩ := (e).surjective j
    rw [hz]
    cases i <;> cases j <;>
      simp only [UnitaryBlockDatum.coordinateBlock,unitaryBlockDiagonal,Matrix.submatrix_apply,
        Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]
    · exact strictMatrix_zero _ _ _ _
    · exact fun _ ↦ rfl
    · exact fun _ ↦ rfl
    · exact strictMatrix_zero _ _ _ _
  refine ⟨⟨P.inclusion z,hr,z,rfl⟩,?_⟩
  apply Prod.ext
  · funext a
    change C.lie (P.inclusion z) ((e) (.inl a.val.1)) ((e) (.inl a.val.2)) = x a
    rw [hz]
    simp only [unitaryBlockDiagonal,Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁,strictMatrix_apply]
  · funext a
    change C.lie (P.inclusion z) ((e) (.inr a.val.1)) ((e) (.inr a.val.2)) = y a
    rw [hz]
    simp only [unitaryBlockDiagonal,Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂,strictMatrix_apply]

/-- The middle degree is the number of strictly off-block compact entries. -/
theorem compactRadical_finrank (hd : d.IsValid) :
    Module.finrank ℂ Q.compactRadical = d.inductionDegree := by
  let v := LinearEquiv.ofBijective Q.compactEntries
    ⟨Q.compactEntries_injective,Q.compactEntries_surjective hd⟩
  rw [v.finrank_eq,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_coe,Fintype.card_coe] <;> rfl

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
