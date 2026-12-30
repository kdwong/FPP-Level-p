import AlgebraicFPP.UnitaryLanglandsMaps
import AlgebraicFPP.UnitaryFirstQuotient
import ClassicalFPP.ConnectedLieSubspaces

/-! Passage from a nonzero principal series map to a quotient on a covering group. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}

variable {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D)
  {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [W : M.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))]

/-- Passing to a connected covering and translating by a scalar
character preserve the conclusion. The image is the whole target
by irreducibility of the target alone. -/
theorem BlockLanglandsMaps.quotient (h : C.BlockLanglandsMaps)
    (hd : d.IsValid) (u : ℝ) (e : l ≃ₗ⁅ℂ⁆ Q.levi) (X : Representations.{0} M)
    (hc : ∀ z : ℂ ⊗[ℝ] A₁, z*z = z → z = 0 ∨ z = 1) (hi : X.IsIrreducible)
    (ha : Q.HasAngularLine u (X.action.comp e.symm.toLieHom))
    (hχ : Q.HasBlockCharacter u (X.action.comp e.symm.toLieHom)) :
    Q.ShiftedPrincipalQuotient e (fun x ↦ -(u : ℂ) * (C.lie (e x).val).trace) X := by
  let ρ := X.action.comp e.symm.toLieHom
  have hs (N : Submodule ℂ X.V) (hn : ∀ x v, v ∈ N → ρ x v ∈ N) : N = ⊥ ∨ N = ⊤ := by
    letI : LieRingModule l X.V := LieRingModule.compLieHom X.V X.action
    letI : LieModule ℂ l X.V := LieModule.compLieHom X.V X.action
    letI : LieModule.IsIrreducible ℂ l X.V :=
      X.lieIrreducible_of_connected W.separates hc hi
    let T : LieSubmodule ℂ l X.V := { N with
      lie_mem := by
        intro x v hv
        have ht := hn (e x) v hv
        change X.action (e.symm (e x)) v ∈ N at ht
        rw [e.symm_apply_apply] at ht
        exact ht }
    rcases IsSimpleOrder.eq_bot_or_eq_top T with ht | ht
    · exact .inl (congrArg LieSubmodule.toSubmodule ht)
    exact .inr (congrArg LieSubmodule.toSubmodule ht)
  obtain ⟨Z,hZ,f,hf,he⟩ := h hd Q u ρ hs ha hχ
  refine ⟨Z,hZ,f,?_,fun x v ↦ ?_⟩
  · apply LinearMap.range_eq_top.mp
    refine (hs (LinearMap.range f) ?_).resolve_left (fun h₀ ↦ hf (LinearMap.range_eq_bot.mp h₀))
    rintro x _ ⟨v,rfl⟩
    rw [← he]
    exact (LinearMap.range f).add_mem ⟨_,rfl⟩ ((LinearMap.range f).smul_mem _ ⟨_,rfl⟩)
  have hx := he (e x) v
  change _ = X.action (e.symm (e x)) (f v) at hx
  rw [e.symm_apply_apply] at hx
  exact hx

end UnitaryMatrixCoordinates

end ClassicalFPP
