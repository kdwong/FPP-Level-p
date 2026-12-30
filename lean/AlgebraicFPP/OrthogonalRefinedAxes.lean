import AlgebraicFPP.OrientedUnitaryLevel
import AlgebraicFPP.OrthogonalIntervalRefinement

/-! The two gradings on all signed axes, including the fixed axes. -/

noncomputable section
open Module Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor ClassicalFPP.SectionFour

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
  {H : Type} [AddCommGroup H] [Module ℂ H] (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (T : H)
local notation "d₀" => (dC) (fun k ↦ e k T)


include s in
theorem PlaneSigns.real_diagonal (h : ∀ i, (s.basis e i T).im = 0) (i : Idx) :
    ((d₀) i).im = 0 := by
  rcases s.axis_cases i with h₀ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [h₀, Complex.zero_im]
  · rw [s.positiveAxis_eval e T,h]
  rw [s.negativeAxis_eval e T,Complex.neg_im,h,neg_zero]

variable (V : H)
local notation "d₁" => (dC) (fun k ↦ e k V)
local notation "C₀" => compactPlaneContent α β ε δ t
variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (ht : ∀ i, (s.basis e i T).re = Sum.elim U.x U.y i)
  (hv : ∀ i, (s.basis e i V).re = intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))

include ht hv in
theorem interval_axis_entries (i : Idx) :
    ∃ x, ((d₀) i).re = intervalGrade U.lower U.upper x ∧
      ((d₁) i).re = intervalRefinement U.lower U.upper x := by
  have h (k : Ix) : Sum.elim U.x U.y k = intervalGrade U.lower U.upper ((C₀) k) := by
    cases k <;> rfl
  rcases s.axis_cases i with h₀ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · refine ⟨0,?_⟩
    simp [h₀,intervalGrade,intervalRefinement]
  · refine ⟨(C₀) j,?_,?_⟩
    · rw [s.positiveAxis_eval e T,ht,h]
    rw [s.positiveAxis_eval e V,hv]
  refine ⟨-(C₀) j,?_,?_⟩
  · rw [s.negativeAxis_eval e T,Complex.neg_re,ht,h,intervalGrade_odd]
  rw [s.negativeAxis_eval e V,Complex.neg_re,hv,intervalRefinement_odd]

include ht hv in
theorem refined_axis_coarsening (i : Idx) :
    intervalGrade U.lower U.upper ((d₁) i).re = ((d₀) i).re := by
  obtain ⟨x,hx,hv'⟩ := interval_axis_entries s e T V (R := R) U ht hv i
  rw [hv',hx,intervalGrade_refinement U.positive U.le]

include ht hv in
theorem refined_axis_complement (hr : ∀ i, (s.basis e i T).im = 0)
    (i j : Idx) (hi : i ∉ intervalSupport (d₀)) (he : (d₀) i = (d₀) j) :
    ((d₁) i).re = ((d₁) j).re := by
  obtain ⟨x,hx,hx'⟩ := interval_axis_entries s e T V (R := R) U ht hv i
  obtain ⟨y,hy,hy'⟩ := interval_axis_entries s e T V (R := R) U ht hv j
  rw [hx',hy',intervalRefinement_eq_iff U.positive U.le,← hx,← hy]
  refine ⟨congrArg Complex.re he,fun h ↦ False.elim (hi ?_)⟩
  have hr' := s.real_diagonal e T hr i
  rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp h with h|h
  · exact Or.inl (Complex.ext h hr')
  exact Or.inr (Complex.ext h (by rw [hr',Complex.neg_im,Complex.one_im,neg_zero]))

end ClassicalFPP.SectionSix
