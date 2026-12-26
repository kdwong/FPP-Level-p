import ClassicalFPP.SectionFiveExchangeConstituentTypes

/-! The sharp local type at a zero line under a negative signed shift. -/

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

/-- At a zero line, a negative signed shift leaves only the row $(l,0)$.
The exclusion of the second row follows from the signed degree bound on
actual submodules, rather than an additional branching assumption. -/
theorem exchangePlane_submodule_zero_negative_shift_type
    (ξ : Weight (p + 1)) (η μ : Weight (q + 1)) (σ : Fin (q + 1) ⊕ Fin (q + 1))
    (hξ : (∑ i, ξ i) = 1) (hη : ∀ i, (η i : ℤ) = minusculeShift μ σ i)
    (hσ : minusculeShiftDegree σ = -1)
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
      (l : ℕ), μ (f 0) = 0 → μ (f 1) = l →
      ∀ (ν : Weight 2), ν 1 ≤ ν 0 → ∀ (u : S), u ≠ 0 →
      (∀ x y : ℂ, ⁅exchangeH x y, u⁆ = ((ν 0 : ℂ) * x + (ν 1 : ℂ) * y) • u) →
      ⁅exchangeE 0, u⁆ = 0 → ⁅exchangeE 1, u⁆ = 0 →
      ∀ (F : S →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ))), F ≠ 0 →
      ν 0 = l ∧ ν 1 = 0 := by
  intro a
  letI : LieRingModule exchangeLie S := LieRingModule.compLieHom S a
  letI : LieModule ℂ exchangeLie S := LieModule.compLieHom S a
  letI : LieRingModule G S := LieRingModule.compLieHom S (exchangeIndependentModuleAction S)
  letI : LieModule ℂ G S := LieModule.compLieHom S (exchangeIndependentModuleAction S)
  intro hi l hμ₀ hμ₁ ν hν u hu hH hE₀ hE₁ F hF
  letI : LieModule.IsIrreducible ℂ exchangeLie S := hi
  have hd := exchangePlane_submodule_signed_degree_bound ξ η μ σ hξ hη v z hv hz e f S hS ν u hu hH
  rw [hμ₀, hμ₁, hσ] at hd
  have ht := exchangePlane_submodule_small_frobenius_types ξ η μ σ hξ hη v z hv hz e f S hS
    hi 0 l (by omega) hμ₀ hμ₁ (by intro he; omega) ν hν u hu hH hE₀ hE₁ F hF
  rcases ht with ⟨_, ht⟩ | ⟨he, _⟩
  · rcases ht with ht | ⟨h₀, h₁⟩
    · exact ht
    · rw [h₀, h₁] at hd
      omega
  · omega

end ClassicalFPP.SectionFive
