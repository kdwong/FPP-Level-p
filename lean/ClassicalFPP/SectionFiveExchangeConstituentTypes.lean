import ClassicalFPP.SectionFiveExchangeConstituentDegree
import ClassicalFPP.SectionFiveExchangeFrobeniusTypes

/-! The local type lists on actual submodules of the original compact tensor. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct DirectSum BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
private local instance fibreGroup (ν : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreRing (ν : Weight 2) :
    LieRingModule G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
private local instance fibreModule (ν : Weight 2) :
    LieModule ℂ G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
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

/-- Every actual irreducible local submodule in the prescribed complementary
weight space, with a nonzero original Frobenius homomorphism, has one of the
two prescribed rows. The upper degree, lower bounds and parity are all
proved from the original representation and coefficient occurrence. -/
theorem exchangePlane_submodule_small_frobenius_types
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
    letI : LieRingModule G S := LieRingModule.compLieHom S (exchangeIndependentModuleAction S)
    letI : LieModule ℂ G S := LieModule.compLieHom S (exchangeIndependentModuleAction S)
    ∀ (_ : LieModule.IsIrreducible ℂ exchangeLie S)
      (k l : ℕ), k ≤ 1 → μ (f 0) = k → μ (f 1) = l →
      (k = 1 → minusculeShiftDegree σ = -1) →
      ∀ (ν : Weight 2), ν 1 ≤ ν 0 → ∀ (u : S), u ≠ 0 →
      (∀ x y : ℂ, ⁅exchangeH x y, u⁆ = ((ν 0 : ℂ) * x + (ν 1 : ℂ) * y) • u) →
      ⁅exchangeE 0, u⁆ = 0 → ⁅exchangeE 1, u⁆ = 0 →
      ∀ (F : S →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![k, l] i) (ℂ × ℂ))), F ≠ 0 →
      (k = 0 ∧ ((ν 0 = l ∧ ν 1 = 0) ∨ (ν 0 = l + 1 ∧ ν 1 = 1))) ∨
        (k = 1 ∧ ((ν 0 = l ∧ ν 1 = 1) ∨ (ν 0 = l + 1 ∧ ν 1 = 0))) := by
  intro a
  letI : LieRingModule exchangeLie S := LieRingModule.compLieHom S a
  letI : LieModule ℂ exchangeLie S := LieModule.compLieHom S a
  letI : LieRingModule G S := LieRingModule.compLieHom S (exchangeIndependentModuleAction S)
  letI : LieModule ℂ G S := LieModule.compLieHom S (exchangeIndependentModuleAction S)
  intro hi k l hk hμ₀ hμ₁ hσ ν hν u hu hH hE₀ hE₁ F hF
  letI : LieModule.IsIrreducible ℂ exchangeLie S := hi
  letI : Module.Finite ℂ S := Module.Finite.of_injective S.incl.toLinearMap Subtype.val_injective
  letI : Nontrivial S := ⟨⟨u, 0, hu⟩⟩
  have hd := exchangePlane_submodule_signed_degree_bound ξ η μ σ hξ hη v z hv hz e f S hS ν u hu hH
  rw [hμ₀, hμ₁] at hd
  have hε : minusculeShiftDegree σ ≤ 1 := by cases σ <;> simp [minusculeShiftDegree]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact Or.inl ⟨rfl, exchangeHighest_weight_zero_frobenius_types l ν hν
      (by omega) u hu hH hE₀ hE₁ F hF⟩
  · have he := hσ rfl
    rw [he] at hd
    exact Or.inr ⟨rfl, exchangeHighest_weight_one_frobenius_types l ν
      (by omega) u hu hH hE₀ hE₁ F hF⟩

end ClassicalFPP.SectionFive
