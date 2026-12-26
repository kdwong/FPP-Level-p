import ClassicalFPP.SectionFiveExchangeComplementWeightSpace

/-! The signed degree bound for actual local submodules of the original tensor. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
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
  [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
private local instance productTensorRing : LieRingModule (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance productTensorModule : LieModule ℂ (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))

/-- The upper degree bound for every actual local submodule lying in the
prescribed complementary weight space. The nonzero joint vector is
constructed by the original subtype inclusion, rather than supplied. -/
theorem exchangePlane_submodule_signed_degree_bound
    (ξ : Weight (p + 1)) (η μ : Weight (q + 1)) (σ : Fin (q + 1) ⊕ Fin (q + 1))
    (hξ : (∑ i, ξ i) = 1) (hη : ∀ i, (η i : ℤ) = minusculeShift μ σ i)
    (v : V) (z : W)
    (hv : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p) (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hz : IsHighestWeightVector (minusculeCartan (I := Fin (q + 1)))
      (minusculePositiveAlgebra q) (minusculeRowWeight (fun i ↦ (η i : ℂ))) z)
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (S : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W))
    (hS : S ≤ exchangePlaneComplementWeightSpace (V := V) (W := W) e f
      (∑ j : ExchangePlaneComplement f, μ j.val)) :
    let a := (LieModule.toEnd ℂ (exchangePlaneLocalLie e f) S).comp
      (exchangePlaneLocalLieEquiv e f).toLieHom
    letI : LieRingModule exchangeLie S := LieRingModule.compLieHom S a
    letI : LieModule ℂ exchangeLie S := LieModule.compLieHom S a
    ∀ (ν : Weight 2) (u : S), u ≠ 0 →
      (∀ x y : ℂ, ⁅exchangeH x y, u⁆ = ((ν 0 : ℂ) * x + (ν 1 : ℂ) * y) • u) →
      ((ν 0 + ν 1 : ℕ) : ℤ) ≤
        (μ (f 0) : ℤ) + (μ (f 1) : ℤ) + 1 + minusculeShiftDegree σ := by
  intro a
  letI : LieRingModule exchangeLie S := LieRingModule.compLieHom S a
  letI : LieModule ℂ exchangeLie S := LieModule.compLieHom S a
  intro ν u hu hH
  have hu' : (u.val : V ⊗[ℂ] W) ≠ 0 := fun hzero ↦ hu (Subtype.ext hzero)
  have ht := congrArg Subtype.val (hH 1 1)
  change exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W)
    (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) u.val =
      ((ν 0 : ℂ) * 1 + (ν 1 : ℂ) * 1) • u.val at ht
  have hlocal : exchangeTensorCompactAction (V := V) (W := W)
      (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) u.val =
        ((ν 0 + ν 1 : ℕ) : ℂ) • u.val := by
    have ht' : exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W)
        (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) u.val =
          ((ν 0 + ν 1 : ℕ) : ℂ) • u.val := by
      simpa only [mul_one, Nat.cast_add] using ht
    have he := congrArg (fun F : (g₁ × g₂) →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) ↦
      F (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) u.val)
      (exchangeTensorCompactLieAction_toLinearMap (p := p) (q := q) (V := V) (W := W))
    exact he.symm.trans ht'
  have hrest := (mem_exchangePlaneComplementWeightSpace e f
    (∑ j : ExchangePlaneComplement f, μ j.val) u.val).mp (hS u.property)
  exact exchangePlane_tensor_signed_shift_degree_bound ξ η μ σ hξ hη v z hv hz e f
    (ν 0 + ν 1) u.val hu' hlocal hrest

end ClassicalFPP.SectionFive
