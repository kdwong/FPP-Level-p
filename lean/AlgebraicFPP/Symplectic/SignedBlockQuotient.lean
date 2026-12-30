import AlgebraicFPP.Symplectic.InverseBlockZeros
import AlgebraicFPP.Symplectic.SignedSymplecticDiagonal

/-! The compact ideal of a signed grading after restriction to a Siegel block. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I R S B C : Type} [Fintype I] [DecidableEq I]
  [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ B] [Algebra ℂ C]

/-- The two halves of a symplectic block impose the same ideal on
the upper invertible matrix. -/
theorem signed_block_quotient
    (W : Matrix (I ⊕ I) (I ⊕ I) R) (M : Matrix.GeneralLinearGroup I S) (v : I → ℂ)
    (f : R →ₐ[ℂ] S) (g : R →ₐ[ℂ] B) (r : S →ₐ[ℂ] C)
    (hW : W.map f = Matrix.fromBlocks M.val 0 0 ((M⁻¹).val.transpose))
    (hg : RingHom.ker g.toRingHom =
      Ideal.span {x | ∃ i j, nativeSignedDiagonal v i ≠ nativeSignedDiagonal v j ∧ x = W i j})
    (hr : RingHom.ker r.toRingHom = Ideal.span {x | ∃ i j, v i ≠ v j ∧ x = M.val i j})
    (k : S →ₐ[ℂ] B) (hk : ∀ x, k (f x) = g x) (x : R) :
    g x = 0 ↔ r (f x) = 0 := by
  have he (i j) : f (W i j) =
      Matrix.fromBlocks M.val 0 0 (M⁻¹).val.transpose i j :=
    congrArg (fun Z ↦ Z i j) hW
  have hz (i j) (hij : v i ≠ v j) : r (M.val i j) = 0 := by
    change M.val i j ∈ RingHom.ker r.toRingHom
    rw [hr]
    exact Ideal.subset_span ⟨i,j,hij,rfl⟩
  constructor
  · have hle : RingHom.ker g.toRingHom ≤ RingHom.ker (r.comp f).toRingHom := by
      rw [hg,Ideal.span_le]
      rintro _ ⟨i,j,hij,rfl⟩
      change r (f (W i j)) = 0
      rw [he]
      cases i with
      | inl i =>
        cases j with
        | inl j => exact hz i j hij
        | inr j => exact map_zero r
      | inr i =>
        cases j with
        | inl j => exact map_zero r
        | inr j =>
          exact block_inverse_map_zero v M r hz j i
            (fun h ↦ hij (congrArg Neg.neg h.symm))
    exact fun h ↦ hle h
  have hle : RingHom.ker r.toRingHom ≤ RingHom.ker k.toRingHom := by
    rw [hr,Ideal.span_le]
    rintro _ ⟨i,j,hij,rfl⟩
    have hu : f (W (.inl i) (.inl j)) = M.val i j := he _ _
    change k (M.val i j) = 0
    rw [← hu,hk]
    change W (.inl i) (.inl j) ∈ RingHom.ker g.toRingHom
    rw [hg]
    exact Ideal.subset_span ⟨.inl i,.inl j,hij,rfl⟩
  intro h
  exact (hk x).symm.trans (hle h)

end ClassicalFPP.SectionFour
