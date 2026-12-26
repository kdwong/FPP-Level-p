import ClassicalFPP.SectionFiveExchangeSignedDegree
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.TensorProduct

/-! The actual invariant complementary-weight space for a two-plane exchange. -/

noncomputable section
open LieAlgebra LieModule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]

/-- The original product Lie action uses the existing pullbacks and tensor
Lie module, preserving the literal tensor product as its vector space. -/
def exchangeTensorCompactLieAction :
    (g₁ × g₂) →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W) := by
  let a := (LieModule.toEnd ℂ g₁ V).comp (LieHom.fst ℂ g₁ g₂)
  let b := (LieModule.toEnd ℂ g₂ W).comp (LieHom.snd ℂ g₁ g₂)
  letI : LieRingModule (g₁ × g₂) V := LieRingModule.compLieHom V a
  letI : LieModule ℂ (g₁ × g₂) V := LieModule.compLieHom V a
  letI : LieRingModule (g₁ × g₂) W := LieRingModule.compLieHom W b
  letI : LieModule ℂ (g₁ × g₂) W := LieModule.compLieHom W b
  exact LieModule.toEnd ℂ (g₁ × g₂) (V ⊗[ℂ] W)

theorem exchangeTensorCompactLieAction_toLinearMap :
    (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W)).toLinearMap =
      exchangeTensorCompactAction (p := p) (q := q) (V := V) (W := W) := by
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro w
  rfl

private local instance productTensorRing : LieRingModule (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance productTensorModule : LieModule ℂ (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))

/-- The local symplectic algebra acts diagonally on the two chosen pairs. -/
def exchangePlanePairedLieHom (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) :
    exchangeLie →ₗ⁅ℂ⁆ (g₁ × g₂) :=
  ((exchangePlaneLeviLieHom e).comp
    (LieHom.inl ℂ exchangeLie (LieAlgebra.Symplectic.sp (ExchangePlaneComplement e) ℂ))).prod
    ((exchangePlaneLeviLieHom f).comp
      (LieHom.inl ℂ exchangeLie (LieAlgebra.Symplectic.sp (ExchangePlaneComplement f) ℂ)))

theorem exchangePlanePairedLieHom_injective
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) :
    Function.Injective (exchangePlanePairedLieHom e f) := by
  intro X Y h
  have hxy : (X, (0 : LieAlgebra.Symplectic.sp (ExchangePlaneComplement e) ℂ)) = (Y, 0) :=
    exchangePlaneLeviLieHom_injective e (congrArg Prod.fst h)
  exact congrArg Prod.fst hxy

/-- The actual local Lie subalgebra of the original compact product. -/
def exchangePlaneLocalLie (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) :
    LieSubalgebra ℂ (g₁ × g₂) := (exchangePlanePairedLieHom e f).range

def exchangePlaneLocalLieEquiv (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) :
    exchangeLie ≃ₗ⁅ℂ⁆ exchangePlaneLocalLie e f :=
  LieEquiv.ofInjective (exchangePlanePairedLieHom e f) (exchangePlanePairedLieHom_injective e f)

private theorem complement_total_commutes {s : ℕ} (e : Fin 2 ↪ Fin s) (X : exchangeLie) :
    ⁅exchangePlaneComplementTotal e, exchangePlaneLeviLieHom e (X, 0)⁆ = 0 := by
  let H := (minusculeDiagonal (fun _ : ExchangePlaneComplement e ↦ (1 : ℂ))).val
  have hz : ⁅((0 : exchangeLie), H), (X, (0 : LieAlgebra.Symplectic.sp (ExchangePlaneComplement e) ℂ))⁆ = 0 := by
    apply Prod.ext <;> simp
  exact ((exchangePlaneLeviLieHom e).map_lie (0, H) (X, 0)).symm.trans
    ((congrArg (exchangePlaneLeviLieHom e) hz).trans (exchangePlaneLeviLieHom e).map_zero)

theorem exchangePlane_complement_commutes
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (Y : exchangePlaneLocalLie e f) :
    ⁅(exchangePlaneComplementTotal e, exchangePlaneComplementTotal f), Y.val⁆ = 0 := by
  obtain ⟨X, hX⟩ := Y.property
  rw [← hX]
  exact Prod.ext (complement_total_commutes e X) (complement_total_commutes f X)

/-- The complementary total acts equivariantly for the actual local Lie
subalgebra. Its equivariance follows from the exact commuting block factors. -/
def exchangePlaneComplementEnd
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) :
    (V ⊗[ℂ] W) →ₗ⁅ℂ,exchangePlaneLocalLie e f⁆ (V ⊗[ℂ] W) := by
  let a := exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W)
  let C := (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f)
  refine { a C with map_lie' := fun {Y w} ↦ ?_ }
  have hz : ⁅a C, a Y.val⁆ = 0 :=
    (a.map_lie C Y.val).symm.trans
      ((congrArg a (exchangePlane_complement_commutes e f Y)).trans a.map_zero)
  have hp := congrArg (fun T : Module.End ℂ (V ⊗[ℂ] W) ↦ T w) hz
  change a C (a Y.val w) - a Y.val (a C w) = 0 at hp
  exact sub_eq_zero.mp hp

/-- The actual complementary-weight space, as an invariant local Lie
submodule of the original tensor representation. -/
def exchangePlaneComplementWeightSpace
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (b : ℕ) :
    LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W) :=
  (exchangePlaneComplementEnd (V := V) (W := W) e f - (b : ℂ) • LieModuleHom.id).ker

theorem mem_exchangePlaneComplementWeightSpace
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (b : ℕ) (w : V ⊗[ℂ] W) :
    w ∈ exchangePlaneComplementWeightSpace (V := V) (W := W) e f b ↔
      exchangeTensorCompactAction (V := V) (W := W)
        (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w = (b : ℂ) • w := by
  change (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W)
    (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w - (b : ℂ) • w = 0) ↔ _
  have he := congrArg (fun F : (g₁ × g₂) →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) ↦
    F (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w)
    (exchangeTensorCompactLieAction_toLinearMap (p := p) (q := q) (V := V) (W := W))
  constructor
  · intro h
    exact he.symm.trans (sub_eq_zero.mp h)
  · intro h
    exact sub_eq_zero.mpr (he.trans h)

end ClassicalFPP.SectionFive
