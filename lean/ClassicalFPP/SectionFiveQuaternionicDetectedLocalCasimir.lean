import ClassicalFPP.SectionFiveQuaternionicDetectedLocalTypes
import ClassicalFPP.SectionFiveExchangeHighestCasimir

/-! The Casimir on the actual classified quaternionic local constituents.

The constituent and its highest row retain the original compact tensor
and the specified local Lie inclusion. Draft awaiting its first examination.
-/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
private local instance : LieRingModule (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance : LieModule ℂ (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))

/-- The full Casimir scalar follows from the highest row of the actual
original local constituent. Both row shapes in the established exchange
classification have second entry at most one. -/
theorem exchangePlaneSubmoduleHighestRow_casimir
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W))
    (hi : LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T)
    (ν : Weight 2) (hdom : ν 1 ≤ ν 0) (hsmall : ν 1 ≤ 1)
    (hν : ExchangePlaneSubmoduleHighestRow e f T ν) :
    let a := (LieModule.toEnd ℂ (exchangePlaneLocalLie e f) T).comp
      (exchangePlaneLocalLieEquiv e f).toLieHom
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T a
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T a
    ∀ u : T, exchangeCompactCasimir u =
      (exchangeCasimir (ν 0 : ℝ) (ν 1 : ℝ) : ℂ) • u := by
  letI : LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T := hi
  letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ (exchangePlaneLocalLie e f) T
  letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
  have hI := lieIrreducible_pullback_equiv (R := ℂ) (L := exchangeLie)
    (K := exchangePlaneLocalLie e f) (M := T) (exchangePlaneLocalLieEquiv e f)
  let a := (LieModule.toEnd ℂ (exchangePlaneLocalLie e f) T).comp
    (exchangePlaneLocalLieEquiv e f).toLieHom
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T a
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T a
  letI : LieModule.IsIrreducible ℂ exchangeLie T := hI
  obtain ⟨v, hv, hH, hE₀, hE₁⟩ := hν
  exact exchangeCompactCasimir_small_highest ν hdom hsmall v hv hH hE₀ hE₁

end ClassicalFPP.SectionFive
