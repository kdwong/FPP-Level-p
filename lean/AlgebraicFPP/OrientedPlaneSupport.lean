import AlgebraicFPP.OrientedUnitaryLevel
import AlgebraicFPP.PlaneComponent

/-! The compact coordinate axes and the supported paired summand. -/

noncomputable section
open Module Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  (R : GradedRows α β ε δ t z p q)
  {H : Type} [AddCommGroup H] [Module ℂ H] (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (T : H)
local notation "d₀" => (dC) (fun k ↦ e k T)

variable [FiniteDimensional ℂ H]
local notation "A₀" => planeAxes (s.basis e)
local notation "d₁" i:arg => (dC) (fun k ↦ e k ((A₀) i))

theorem PlaneSigns.unitaryAxis_eval (i : Fin (p + q)) :
    (d₀) (s.unitaryAxis R i) =
      s.basis e (R.inclusion (finSumFinEquiv.symm i)) T :=
  s.positiveAxis_eval e T _

theorem PlaneSigns.unitaryAxis_outside (i : Ix) (hi : i ∉ Set.range R.inclusion) :
    (d₁ i) ∘ s.unitaryAxis R = 0 := by
  funext k
  rw [Function.comp_apply,s.unitaryAxis_eval R e ((A₀) i) k,planeAxes_coordinate]
  exact if_neg (fun he ↦ hi ⟨_,he⟩)

theorem PlaneSigns.axis_diagonal_nonzero (i : Ix) (k : Idx) (h : (d₁ i) k ≠ 0) :
    k = s.positiveAxis i ∨ k = (opp) (s.positiveAxis i) := by
  rcases s.axis_cases k with hz|⟨j,rfl⟩|⟨j,rfl⟩
  · exact (h (hz _)).elim
  · rw [s.positiveAxis_eval e ((A₀) i) j,planeAxes_coordinate] at h
    by_cases hj : j = i
    · exact Or.inl (congrArg s.positiveAxis hj)
    exact (h (if_neg hj)).elim
  rw [s.negativeAxis_eval e ((A₀) i) j,planeAxes_coordinate] at h
  by_cases hj : j = i
  · subst j
    exact Or.inr rfl
  rw [if_neg hj,neg_zero] at h
  exact (h rfl).elim

theorem PlaneSigns.axis_supported
    (E : PairedLevel (opp) (intervalSupport (d₀)) (d₀) 1 (s.unitaryAxis R))
    (i : Ix) (hi : i ∈ Set.range R.inclusion) :
    Supported (intervalSupport (d₀)) (Matrix.diagonal (d₁ i)) := by
  obtain ⟨j,rfl⟩ := hi
  have he := E.eigen (finSumFinEquiv j)
  rw [PlaneSigns.unitaryAxis,Equiv.symm_apply_apply] at he
  intro k l h
  have hkl : k = l := by
    by_contra hn
    exact h (Matrix.diagonal_apply_ne _ hn)
  subst l
  rw [Matrix.diagonal_apply_eq] at h
  suffices hk : k ∈ intervalSupport (d₀) from ⟨hk,hk⟩
  rcases s.axis_diagonal_nonzero e _ k h with rfl | rfl
  · exact (E.support _).mpr (Or.inl he)
  exact (E.support _).mpr (Or.inr ((E.odd _).trans (congrArg Neg.neg he)))

end ClassicalFPP.SectionSix
