import AlgebraicFPP.OrientedPlaneSupport

/-! Oriented compact axes of a single positive eigenvalue. -/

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

variable {w : Fin a ⊕ Fin b → ℝ} {x : ℝ} {n : ℕ}
  (f : Fin n ≃ {i // w i = x})
  {H : Type} [AddCommGroup H] [Module ℂ H] (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (T : H)
local notation "d₀" => (dC) (fun k ↦ e k T)

def PlaneSigns.fibreAxis (i : Fin n) : Idx := s.positiveAxis (f i).val

def fibreSupport (d : Idx → ℂ) (x : ℝ) : Set (Idx) :=
  {i | d i = (x : ℂ) ∨ d i = -(x : ℂ)}

local notation "S₀" => fibreSupport (d₀) x
local notation "F₀" => PairedLevel (opp) (S₀) (d₀) (x : ℂ) (s.fibreAxis f)

theorem PlaneSigns.fibreAxis_level (hx : 0 < x) (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, s.basis e i T = (w i : ℂ)) : F₀ := by
  refine ⟨orthogonalCompactOpposite_involutive _ _ _ _,
    signatureCartanDiagonalCoordinate_opposite _,Complex.ofReal_ne_zero.mpr hx.ne',
    s.positiveAxis_injective.comp (Subtype.val_injective.comp f.injective),
    ?_,fun _ ↦ Iff.rfl⟩
  intro k
  constructor
  · rintro ⟨i,rfl⟩
    rw [PlaneSigns.fibreAxis,s.positiveAxis_eval e T,hg,(f i).property]
  intro hk
  rcases s.axis_cases k with hz|⟨i,rfl⟩|⟨i,rfl⟩
  · exact (hx.ne' (Complex.ofReal_eq_zero.mp (hk.symm.trans (hz _)))).elim
  · rw [s.positiveAxis_eval e T i,hg,Complex.ofReal_inj] at hk
    refine ⟨f.symm ⟨i,hk⟩,?_⟩
    rw [PlaneSigns.fibreAxis,Equiv.apply_symm_apply]
  rw [s.negativeAxis_eval e T i,hg] at hk
  have he := congrArg Complex.re hk
  rw [Complex.neg_re,Complex.ofReal_re,Complex.ofReal_re] at he
  linarith [hw i]

variable [FiniteDimensional ℂ H]
local notation "A₀" => planeAxes (s.basis e)
local notation "d₁" i:arg => (dC) (fun k ↦ e k ((A₀) i))

theorem PlaneSigns.fibreAxis_supported (E : F₀) (i : Fin n) :
    Supported (S₀) (Matrix.diagonal (d₁ (f i).val)) := by
  have he := E.eigen i
  rw [PlaneSigns.fibreAxis] at he
  intro k l h
  have hkl : k = l := by
    by_contra hn
    exact h (Matrix.diagonal_apply_ne _ hn)
  subst l
  rw [Matrix.diagonal_apply_eq] at h
  suffices hk : k ∈ S₀ from ⟨hk,hk⟩
  rcases s.axis_diagonal_nonzero e _ k h with rfl | rfl
  · exact (E.support _).mpr (Or.inl he)
  exact (E.support _).mpr (Or.inr ((E.odd _).trans (congrArg Neg.neg he)))

theorem PlaneSigns.fibreAxis_entry (i l r : Fin n) :
    Matrix.diagonal (d₁ (f i).val) (s.fibreAxis f l) (s.fibreAxis f r) =
      Matrix.single i i (1 : ℂ) l r := by
  have hi : Function.Injective (s.fibreAxis f) :=
    s.positiveAxis_injective.comp (Subtype.val_injective.comp f.injective)
  simp only [Matrix.diagonal_apply,hi.eq_iff]
  rw [PlaneSigns.fibreAxis,s.positiveAxis_eval e,planeAxes_coordinate]
  have hf : (f l).val = (f i).val ↔ l = i :=
    (Subtype.val_injective.comp f.injective).eq_iff
  simp only [hf]
  by_cases h : l = r
  · subst r
    simp [Matrix.single_apply,eq_comm]
  by_cases k : l = i
  · subst l
    simp [Matrix.single_apply,h,Ne.symm h]
  simp [Matrix.single_apply,h,k,Ne.symm k]

end ClassicalFPP.SectionSix
