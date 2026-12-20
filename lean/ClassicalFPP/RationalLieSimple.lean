import ClassicalFPP.RationalConnectedIntertwiners

/-! Lie irreducibility implies simplicity of a rational representation. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open LieAlgebra LieModule
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.RationalComodule

/-- A rational representation that is irreducible under its algebraic tangent
Lie algebra is simple as a rational representation. -/
theorem simple_of_lieIrreducible
    {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V]
    (hI :
      letI : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) V :=
        LieRingModule.compLieHom V (lieAction V)
      letI : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) V :=
        LieModule.compLieHom V (lieAction V)
      LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) V) :
    Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤ := by
  letI : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) V :=
    LieRingModule.compLieHom V (lieAction V)
  letI : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) V :=
    LieModule.compLieHom V (lieAction V)
  letI : LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) V := hI
  haveI : Nontrivial V := by
    by_contra hn
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    have htop : (⊤ : LieSubmodule ℂ (AlgebraicGroupLieAlgebra ℂ B) V) = ⊥ :=
      (LieSubmodule.eq_bot_iff (N := ⊤)).mpr
        (by intro v _; exact Subsingleton.elim v 0)
    exact (top_ne_bot : (⊤ : LieSubmodule ℂ (AlgebraicGroupLieAlgebra ℂ B) V) ≠ ⊥) htop
  constructor
  · infer_instance
  · intro S
    let N : LieSubmodule ℂ (AlgebraicGroupLieAlgebra ℂ B) V :=
      { S.toSubmodule with
        lie_mem := by
          intro D v hv
          let x : S := ⟨v, hv⟩
          have h := differential_natural D S.subtype x
          change lieAction V D v = S.subtype (lieAction S D x) at h
          change lieAction V D v ∈ S.toSubmodule
          rw [h]
          exact (lieAction S D x).property }
    rcases IsSimpleOrder.eq_bot_or_eq_top N with hN | hN
    · left
      apply TauCeti.Subcomodule.toSubmodule_eq_bot.mp
      have heq : N.toSubmodule = (⊥ : Submodule ℂ V) := by rw [hN]; rfl
      exact (show S.toSubmodule = N.toSubmodule from rfl).trans heq
    · right
      apply TauCeti.Subcomodule.toSubmodule_eq_top.mp
      have heq : N.toSubmodule = (⊤ : Submodule ℂ V) := by rw [hN]; rfl
      exact (show S.toSubmodule = N.toSubmodule from rfl).trans heq

end ClassicalFPP.RationalComodule
