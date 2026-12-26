import ClassicalFPP.SectionFiveExchangePlaneAdjoint
import ClassicalFPP.HermitianLieConstituentDetection
import ClassicalFPP.TensorLieAdjoint

/-! Irreducible constituents detected inside the actual local complementary weight space. -/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ

/-- The adjoint on the actual local subalgebra is the restriction of
the componentwise matrix adjoint of the original compact product. -/
def exchangePlaneLocalAdjoint
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (X : exchangePlaneLocalLie e f) : exchangePlaneLocalLie e f := by
  refine ⟨(compactSymplecticAdjoint X.val.1, compactSymplecticAdjoint X.val.2), ?_⟩
  obtain ⟨Y, hY⟩ := X.property
  exact ⟨compactSymplecticAdjoint Y,
    (exchangePlanePairedLieHom_adjoint e f Y).symm.trans
      (congrArg (fun Z : g₁ × g₂ ↦
        (compactSymplecticAdjoint Z.1, compactSymplecticAdjoint Z.2)) hY)⟩

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]

private local instance productTensorRing : LieRingModule (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance productTensorModule : LieModule ℂ (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))

/-- The original tensor Lie action has the componentwise compact adjoint. -/
theorem exchangeTensorCompactLieAction_adjoint
    (hV : ∀ X : g₁, ∀ u v : V, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, v⁆⟫_ℂ)
    (hW : ∀ X : g₂, ∀ u v : W, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, v⁆⟫_ℂ)
    (X : g₁ × g₂) (u v : V ⊗[ℂ] W) :
    ⟪⁅X, u⁆, v⟫_ℂ =
      ⟪u, ⁅(compactSymplecticAdjoint X.1, compactSymplecticAdjoint X.2), v⁆⟫_ℂ := by
  let a := (LieModule.toEnd ℂ g₁ V).comp (LieHom.fst ℂ g₁ g₂)
  let b := (LieModule.toEnd ℂ g₂ W).comp (LieHom.snd ℂ g₁ g₂)
  letI : LieRingModule (g₁ × g₂) V := LieRingModule.compLieHom V a
  letI : LieModule ℂ (g₁ × g₂) V := LieModule.compLieHom V a
  letI : LieRingModule (g₁ × g₂) W := LieRingModule.compLieHom W b
  letI : LieModule ℂ (g₁ × g₂) W := LieModule.compLieHom W b
  exact tensor_lie_adjoint
    (fun Z : g₁ × g₂ ↦ (compactSymplecticAdjoint Z.1, compactSymplecticAdjoint Z.2))
    (fun Z ↦ hV Z.1) (fun Z ↦ hW Z.2) X u v

/-- Every linear map nonzero on the actual complementary Cartan weight
space detects an irreducible submodule contained in that same space. -/
theorem exchangePlaneComplement_exists_irreducible_detected
    [Module.Finite ℂ V] [Module.Finite ℂ W]
    (hV : ∀ X : g₁, ∀ u v : V, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, v⁆⟫_ℂ)
    (hW : ∀ X : g₂, ∀ u v : W, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, v⁆⟫_ℂ)
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (b : ℕ)
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (F : (V ⊗[ℂ] W) →ₗ[ℂ] Z)
    (hF : F.comp (exchangePlaneComplementWeightSpace (V := V) (W := W) e f b).incl.toLinearMap ≠ 0) :
    ∃ T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W),
      T ≤ exchangePlaneComplementWeightSpace (V := V) (W := W) e f b ∧
      LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T ∧
      F.comp T.incl.toLinearMap ≠ 0 := by
  have hadj (X : exchangePlaneLocalLie e f) (u v : V ⊗[ℂ] W) :
      ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅exchangePlaneLocalAdjoint e f X, v⁆⟫_ℂ :=
    exchangeTensorCompactLieAction_adjoint hV hW X.val u v
  exact exists_irreducible_lieSubmodule_detected_of_adjoint
    (exchangePlaneLocalAdjoint e f) hadj
    (exchangePlaneComplementWeightSpace (V := V) (W := W) e f b) F hF

end ClassicalFPP.SectionFive
