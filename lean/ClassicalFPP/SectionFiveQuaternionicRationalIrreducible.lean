import ClassicalFPP.SectionFiveQuaternionicDefiningBlockEquiv

/-! Irreducibility of an original rational compact type under the standard
symplectic Lie algebra. -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open LieAlgebra
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFive

/-- Every irreducible rational compact type of the original quaternionic
factor is irreducible under the standard complex symplectic Lie algebra. -/
theorem originalCompactType_symplecticIrreducible (r : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra r)) :
    letI := τ.action
    let d := (lieAction (Fin τ.dim → ℂ)).comp
      (quaternionicCompactDefiningLieEquiv r).symm.toLieHom
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
    LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := by
  intro d
  letI := τ.action
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  apply LieModule.IsIrreducible.mk
  intro N hN
  have hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)) v,
      v ∈ N.toSubmodule → lieAction (Fin τ.dim → ℂ) D v ∈ N.toSubmodule := by
    intro D v hv
    have h := N.lie_mem (x := quaternionicCompactDefiningLieEquiv r D) hv
    change (lieAction (Fin τ.dim → ℂ)
      ((quaternionicCompactDefiningLieEquiv r).symm
        (quaternionicCompactDefiningLieEquiv r D))) v ∈ N.toSubmodule at h
    simpa only [LieEquiv.symm_apply_apply] using h
  let S := quaternionicCompactLieStableSubcomodule r N.toSubmodule hS
  have hcarrier : S.toSubmodule = N.toSubmodule :=
    quaternionicCompactLieStableSubcomodule_toSubmodule r N.toSubmodule hS
  rcases τ.simple.2 S with hs | hs
  · have hbot : N = ⊥ := LieSubmodule.toSubmodule_injective
      (hcarrier.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hs))
    exact (hN hbot).elim
  · exact LieSubmodule.toSubmodule_injective
      (hcarrier.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_top.mpr hs))

end ClassicalFPP.SectionFive
