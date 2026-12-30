import AlgebraicFPP.OrthogonalPlaneSigns
import ClassicalFPP.PairedLevelEquiv

/-! Labelling the two eigenvectors of each oriented plane. -/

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

namespace PlaneSigns

def positiveAxis (i : Ix) : Idx := s.axes
  (Sum.elim (fun k ↦ .inl (.inr (.inl k))) (fun k ↦ .inr (.inr (.inl k))) i)

theorem positiveAxis_injective : Function.Injective s.positiveAxis := by
  intro i j h
  unfold positiveAxis at h
  replace h := s.axes_involutive.injective h
  cases i <;> cases j <;> simp at h ⊢ <;> exact h

theorem axis_cases (i : Idx) :
    (∀ x, (dC) x i = 0) ∨ (∃ k, i = s.positiveAxis k) ∨
      (∃ k, i = (opp) (s.positiveAxis k)) := by
  obtain ⟨i,rfl⟩ := s.axes_involutive.surjective i
  rcases i with (z|i|i)|(z|i|i)
  · exact Or.inl (fun _ ↦ rfl)
  · exact Or.inr (Or.inl ⟨.inl i,rfl⟩)
  · refine Or.inr (Or.inr ⟨.inl i,?_⟩)
    cases h : s.top.flip i <;>
      simp [axes,positiveAxis,RowSigns.axis,h,orthogonalCompactOpposite,compactRowOpposite]
  · exact Or.inl (fun _ ↦ rfl)
  · exact Or.inr (Or.inl ⟨.inr i,rfl⟩)
  refine Or.inr (Or.inr ⟨.inr i,?_⟩)
  cases h : s.bottom.flip i <;>
    simp [axes,positiveAxis,RowSigns.axis,h,orthogonalCompactOpposite,compactRowOpposite]

variable {H : Type} [AddCommGroup H] [Module ℂ H] (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H))

theorem positiveAxis_eval (Y : H) (i : Ix) :
    (dC) (fun k ↦ e k Y) (s.positiveAxis i) = s.basis e i Y := by
  rw [positiveAxis,s.diagonal]
  cases i <;> rfl

theorem negativeAxis_eval (Y : H) (i : Ix) :
    (dC) (fun k ↦ e k Y) ((opp) (s.positiveAxis i)) = -s.basis e i Y := by
  rw [signatureCartanDiagonalCoordinate_opposite,s.positiveAxis_eval e Y i]

end PlaneSigns
end ClassicalFPP.SectionSix
