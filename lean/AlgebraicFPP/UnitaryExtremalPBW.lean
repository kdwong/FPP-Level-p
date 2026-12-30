import AlgebraicFPP.UnitaryExtremalOperator
import AlgebraicFPP.UnitaryRowActions
import AlgebraicFPP.UnitaryRowExtremal
import AlgebraicFPP.UnitaryTwoRowEntries
import ClassicalFPP.EnvelopingPBWPair

/-! Extremal operators in finite PBW coefficients. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "I" => Fin (p+q)
open UnitaryPieri TauCeti.UniversalEnvelopingAlgebra
local notation "i₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "i₂" => (fun i : Fin q ↦ finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q))
local notation:max "E₀" m:arg => envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m
local notation:max "j₀" m:arg => envelopingPBWEmbedding P R.preservesBracket R.separates R.adjoint_differential m

/-- An extremal operator belongs to a finite PBW coefficient. In
that coefficient it satisfies the two row conditions independently. -/
theorem pbw_extremal {μ ν : UnitaryWeight p q} {a : Uₐ}
    (ha : C.ExtremalOperator μ ν a) :
    ∃ (m : ℕ) (w : (E₀ m).V), (j₀ m) w = a ∧
      (w ≠ 0 → RowExtremal (C.topAction (E₀ m)) μ.top ν.top w) ∧
      (w ≠ 0 → RowExtremal (C.bottomAction (E₀ m)) μ.bottom ν.bottom w) := by
  obtain ⟨m,hm⟩ := exists_mem_pbwFiltration ℂ g a
  let w : (E₀ m).V := ⟨a,hm⟩
  let j := j₀ m
  have hw : j w = a := rfl
  have hj : Function.Injective j := fun _ _ he ↦ Subtype.ext he
  have he (X : UnitaryMatrixLie p q) :
      j ((E₀ m).action (C.lie.symm X) w) = ⁅ιₐ (C.lie.symm X),a⁆ := rfl
  have h₁ (X : Matrix (Fin p) (Fin p) ℂ) :
      j (C.topAction (E₀ m) X w) = ⁅ιₐ (C.lie.symm (leftBlock p q X)),a⁆ := he _
  have h₂ (X : Matrix (Fin q) (Fin q) ℂ) :
      j (C.bottomAction (E₀ m) X w) = ⁅ιₐ (C.lie.symm (rightBlock p q X)),a⁆ := he _
  refine ⟨m,w,hw,fun hn ↦ ⟨hn,?_,?_⟩,fun hn ↦ ⟨hn,?_,?_⟩⟩
  · intro x
    have hX := block_diagonal_join x (fun _ : Fin q ↦ 0)
    rw [show (diagonal fun _ : Fin q ↦ (0 : ℂ)) = 0 by simp] at hX
    change leftBlock p q (diagonal x) = _ at hX
    apply hj
    rw [h₁,hX,ha.1,map_smul,hw,sum_matrix_entries,sum_matrix_entries]
    simp [sub_mul,Finset.sum_sub_distrib]
  · intro i l hil
    have h := ha.2 (i₁ i) (i₁ l) (by simpa using hil.ne) (by simp [UnitarySection.row])
    rcases h with h|h
    · left
      apply hj
      rw [h₁,leftBlock_single,map_zero,h]
    right
    apply hj
    rw [h₁,leftBlock_single,map_zero,h]
  · intro x
    have hX := block_diagonal_join (fun _ : Fin p ↦ 0) x
    rw [show (diagonal fun _ : Fin p ↦ (0 : ℂ)) = 0 by simp] at hX
    change rightBlock p q (diagonal x) = _ at hX
    apply hj
    rw [h₂,hX,ha.1,map_smul,hw,sum_matrix_entries,sum_matrix_entries]
    simp [sub_mul,Finset.sum_sub_distrib]
  intro i l hil
  have h := ha.2 (i₂ i) (i₂ l) (by simpa using hil.ne) (by simp [UnitarySection.row])
  rcases h with h|h
  · left
    apply hj
    rw [h₂,rightBlock_single,map_zero,h]
  right
  apply hj
  rw [h₂,rightBlock_single,map_zero,h]

end UnitaryMatrixCoordinates

end ClassicalFPP
