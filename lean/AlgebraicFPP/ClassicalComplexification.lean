import AlgebraicFPP.SimpleComplexification
import AlgebraicFPP.RealRestrictionEquivalence
import SharedGK.Modules.Basic

noncomputable section
open scoped TensorProduct ComplexConjugate
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ABPTV.Complexification

variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "Ideals" => LieIdeal ℂ (ℂ ⊗[ℝ] g)


open TauCeti

/-- A Cartan subalgebra and a simple system of a prescribed Dynkin type. -/
def HasType (l : Type) [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
    (t : DynkinType) : Prop :=
  ∃ hK : IsKilling ℂ l,
    letI := hK
    ∃ (h : LieSubalgebra ℂ l) (hh : h.IsCartanSubalgebra),
      letI := hh
      ∃ b : (IsKilling.rootSystem h).Base, HasCartanType _ b t

/-- The possible simple types, with the low-rank coincidences counted once. -/
theorem classical_types {l : Type} [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
    (h : HasClassicalComplexLieAlgebra l) (J : LieIdeal ℂ l) (ha : IsAtom J) :
    (∃ r, 1 ≤ r ∧ HasType J (.A r)) ∨
    (∃ r, 2 ≤ r ∧ HasType J (.B r)) ∨
    (∃ r, 3 ≤ r ∧ HasType J (.C r)) ∨
    (∃ r, 4 ≤ r ∧ HasType J (.D r)) := by
  obtain ⟨hk,H,hH,b,t,ht,hc,hb⟩ := h J ha
  cases t with
  | A r => exact Or.inl ⟨r,ht,hk,H,hH,b,hb⟩
  | B r => exact Or.inr (Or.inl ⟨r,ht,hk,H,hH,b,hb⟩)
  | C r => exact Or.inr (Or.inr (Or.inl ⟨r,ht,hk,H,hH,b,hb⟩))
  | D r => exact Or.inr (Or.inr (Or.inr ⟨r,ht,hk,H,hH,b,hb⟩))
  | _ => cases hc

variable [FiniteDimensional ℝ g] [IsSimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- A real simple classical algebra is a real form of a simple classical
algebra or the restriction of scalars of such an algebra. -/
theorem classical_alternatives (h : HasClassicalComplexLieAlgebra (𝔤)) :
    ∃ J : Ideals, IsAtom J ∧ IsSimple ℂ J ∧
      ((IsSimple ℂ (𝔤) ∧ Nonempty ((𝔤) ≃ₗ⁅ℂ⁆ J)) ∨
       Nonempty (g ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ J)) ∧
      (    (∃ r, 1 ≤ r ∧ HasType J (.A r)) ∨
       (∃ r, 2 ≤ r ∧ HasType J (.B r)) ∨
       (∃ r, 3 ≤ r ∧ HasType J (.C r)) ∨
       (∃ r, 4 ≤ r ∧ HasType J (.D r))) := by
  rcases simple_or_conjugate_pair g with hs|⟨J,ha,_,hc,hj,_⟩
  · letI := hs
    have ht : IsAtom (⊤ : Ideals) := isSimpleOrder_iff_isAtom_top.mp inferInstance
    exact ⟨⊤,ht,IsSemisimple.isSimple_of_isAtom _ ht,
      Or.inl ⟨hs,⟨LieIdeal.topEquiv.symm⟩⟩,classical_types h _ ht⟩
  · exact ⟨J,ha,hj,Or.inr ⟨realEquivalence hc⟩,classical_types h J ha⟩

end ClassicalFPP.ABPTV.Complexification
