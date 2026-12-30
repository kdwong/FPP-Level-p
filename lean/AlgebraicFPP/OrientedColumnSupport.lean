import AlgebraicFPP.OrientedUnitaryAxes
import ClassicalFPP.PairedLevel

/-! The compact centralizer preserves each definite part of the
positive eigenspace. -/

noncomputable section
open Module Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionFour

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  (R : GradedRows α β ε δ t z p q)
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "y₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "y₂" => (fun j : Fin q ↦ finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q))
local notation "c₁" => ((c₀) ∘ s.unitaryAxis R)


theorem PlaneSigns.unitaryAxis_top_range (i : Fin (p+q)) :
    i ∈ Set.range (y₁) ↔ (c₁) i = true := by
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
  · exact iff_of_true ⟨i,rfl⟩ (s.unitaryAxis_top R i)
  rw [s.unitaryAxis_bottom]
  constructor
  · rintro ⟨k,h⟩
    cases finSumFinEquiv.injective h
  simp

theorem PlaneSigns.unitaryAxis_bottom_range (i : Fin (p+q)) :
    i ∈ Set.range (y₂) ↔ (c₁) i = false := by
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
  · rw [s.unitaryAxis_top]
    constructor
    · rintro ⟨k,h⟩
      cases finSumFinEquiv.injective h
    simp
  exact iff_of_true ⟨i,rfl⟩ (s.unitaryAxis_bottom R i)

end ClassicalFPP.SectionSix

namespace ClassicalFPP.CompactFactor.PairedLevel
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

theorem definite_part {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {o : J → J} {s : Set J} {d : J → ℂ} {a : ℂ} {j : I → J}
    (E : PairedLevel o s d a j) {n : ℕ} (u : Fin n → I) (c : J → Bool) (b : Bool)
    (hu : ∀ i, i ∈ Set.range u ↔ (c ∘ j) i = b)
    (X : Matrix J J ℂ) (hc : ⁅X,diagonal d⁆ = 0) (hX : matrixTheta c X = X)
    (k : J) (l : Fin n) (hne : X k ((j ∘ u) l) ≠ 0) : k ∈ Set.range (j ∘ u) := by
  have he := (commute_diagonal_iff _ _).mp hc _ _ hne
  obtain ⟨i,rfl⟩ := (E.image k).mpr (he.trans (E.eigen (u l)))
  have hh : c (j i) = c ((j ∘ u) l) := by
    by_contra h
    exact hne ((matrixTheta_eq_self_iff _ _).mp hX _ _ h)
  obtain ⟨m,rfl⟩ := (hu i).mpr (hh.trans ((hu _).mp ⟨l,rfl⟩))
  exact ⟨m,rfl⟩

end ClassicalFPP.CompactFactor.PairedLevel
