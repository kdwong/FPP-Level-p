import AlgebraicFPP.OrientedPlaneIndex
import AlgebraicFPP.OrthogonalGradedRows
import AlgebraicFPP.PositiveInterval

/-! The eigenspace of eigenvalue one on a positive interval. -/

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

def PlaneSigns.unitaryAxis (i : Fin (p + q)) : Idx :=
  s.positiveAxis (R.inclusion (finSumFinEquiv.symm i))

theorem PlaneSigns.unitaryAxis_injective : Function.Injective (s.unitaryAxis R) :=
  s.positiveAxis_injective.comp (R.inclusion.injective.comp finSumFinEquiv.symm.injective)

def intervalSupport (d : Idx → ℂ) : Set (Idx) := {i | d i = 1 ∨ d i = -1}

namespace PositiveInterval
variable {R} (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β)
  (hg : ∀ i, s.basis e i T = (↑(Sum.elim U.x U.y i) : ℂ))

include hα hβ in
theorem included_grade (i : Ix) :
    Sum.elim U.x U.y i = 1 ↔ i ∈ Set.range R.inclusion := by
  rw [R.range_iff]
  cases i with
  | inl i => exact ((U.first hα hβ).grade i).trans (R.top_range i)
  | inr j => exact ((U.second hα hβ).grade j).trans (R.bottom_range j)

include hα hβ hg in
theorem paired :
    PairedLevel (opp) (intervalSupport (d₀)) (d₀) 1 (s.unitaryAxis R) := by
  refine ⟨orthogonalCompactOpposite_involutive _ _ _ _,
    signatureCartanDiagonalCoordinate_opposite _,one_ne_zero,s.unitaryAxis_injective R,
    ?_,fun _ ↦ Iff.rfl⟩
  have h (i : Ix) : (d₀) (s.positiveAxis i) = 1 ↔ i ∈ Set.range R.inclusion := by
    rw [s.positiveAxis_eval e T i,hg,Complex.ofReal_eq_one]
    exact U.included_grade (R := R) hα hβ i
  intro k
  constructor
  · rintro ⟨j,rfl⟩
    exact (h _).mpr ⟨finSumFinEquiv.symm j,rfl⟩
  intro hk
  rcases s.axis_cases k with hz|⟨i,rfl⟩|⟨i,rfl⟩
  · exact (zero_ne_one ((hz _).symm.trans hk)).elim
  · obtain ⟨j,rfl⟩ := (h i).mp hk
    exact ⟨finSumFinEquiv j,by rw [PlaneSigns.unitaryAxis,Equiv.symm_apply_apply]⟩
  rw [s.negativeAxis_eval e T i,hg] at hk
  have hn : 0 ≤ Sum.elim U.x U.y i := by
    cases i with
    | inl i => exact U.x_nonneg i
    | inr i => exact U.y_nonneg i
  have he := congrArg Complex.re hk
  rw [Complex.neg_re,Complex.ofReal_re,Complex.one_re] at he
  linarith

end PositiveInterval
end ClassicalFPP.SectionSix
