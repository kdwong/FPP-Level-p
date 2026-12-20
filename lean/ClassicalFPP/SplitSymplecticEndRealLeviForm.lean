import ClassicalFPP.SplitSymplecticEndRealLeviQuotient
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! The symplectic form on the quotient of the real line parabolic. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open LinearMap (BilinForm)
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (n : ℕ) (i : Fin n)
local notation "V" => (Fin n ⊕ Fin n) → ℝ
local notation "e₀" => (Pi.single (Sum.inl i) (1 : ℝ) : V)

/-- The restriction of the standard symplectic form to the perpendicular
of the distinguished line. -/
def realPerpForm : BilinForm ℝ (realLinePerp n i) :=
  (J (Fin n) ℝ).toBilin'.comp
    (Submodule.subtype (realLinePerp n i))
    (Submodule.subtype (realLinePerp n i))

theorem realPerpForm_apply (v w : realLinePerp n i) :
    realPerpForm n i v w = dotProduct v.val (J (Fin n) ℝ *ᵥ w.val) := by
  simp [realPerpForm, Matrix.toBilin'_apply']

theorem realPerpForm_line_left (w : realLinePerp n i) :
    realPerpForm n i ⟨e₀, realLine_mem_perp n i⟩ w = 0 := by
  rw [realPerpForm_apply, realLine_symplectic_pair]
  exact neg_eq_zero.mpr w.property

theorem realPerpForm_line_right (v : realLinePerp n i) :
    realPerpForm n i v ⟨e₀, realLine_mem_perp n i⟩ = 0 := by
  rw [realPerpForm_apply]
  have hv : v.val (Sum.inr i) = 0 := v.property
  simpa [J, Matrix.fromBlocks_mulVec, dotProduct, Pi.single_apply, Matrix.one_apply,
    Matrix.neg_mulVec, Matrix.one_mulVec] using hv

theorem realLineInsidePerp_le_ker :
    realLineInsidePerp n i ≤ (realPerpForm n i).ker := by
  apply Submodule.span_le.mpr
  intro v hv
  have hv' : v = (⟨e₀, realLine_mem_perp n i⟩ : realLinePerp n i) :=
    Set.mem_singleton_iff.mp hv
  subst v
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro w
  exact realPerpForm_line_left n i w

theorem realLineInsidePerp_le_flip_ker :
    realLineInsidePerp n i ≤ (realPerpForm n i).flip.ker := by
  apply Submodule.span_le.mpr
  intro v hv
  have hv' : v = (⟨e₀, realLine_mem_perp n i⟩ : realLinePerp n i) :=
    Set.mem_singleton_iff.mp hv
  subst v
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro w
  exact realPerpForm_line_right n i w

/-- The form induced on the quotient by the distinguished isotropic line. -/
def realLeviQuotientForm :
    BilinForm ℝ ((realLinePerp n i) ⧸ realLineInsidePerp n i) :=
  (realPerpForm n i).liftQ₂ (realLineInsidePerp n i) (realLineInsidePerp n i)
    (realLineInsidePerp_le_ker n i) (realLineInsidePerp_le_flip_ker n i)

theorem realLeviQuotientForm_mk (v w : realLinePerp n i) :
    realLeviQuotientForm n i ⟦v⟧ ⟦w⟧ =
      dotProduct v.val (J (Fin n) ℝ *ᵥ w.val) := by
  change (realPerpForm n i) v w = _
  exact realPerpForm_apply n i v w

/-- The form induced on the quotient is alternating. -/
theorem realLeviQuotientForm_isAlt : (realLeviQuotientForm n i).IsAlt := by
  intro x
  induction x using Quotient.inductionOn with
  | _ v =>
    rw [realLeviQuotientForm_mk]
    have h := Matrix.dotProduct_transpose_mulVec
      (J (Fin n) ℝ) v.val v.val
    rw [J_transpose, Matrix.neg_mulVec, dotProduct_neg] at h
    linarith

private theorem inl_single_mem_perp (j : Fin n) :
    (Pi.single (Sum.inl j) (1 : ℝ) : V) ∈ realLinePerp n i := by
  simp [realLinePerp, realLinePerpFunctional]

private theorem inr_single_mem_perp (j : Fin n) (hji : j ≠ i) :
    (Pi.single (Sum.inr j) (1 : ℝ) : V) ∈ realLinePerp n i := by
  simp [realLinePerp, realLinePerpFunctional, hji]

private theorem realPerpForm_inl_single (v : realLinePerp n i) (j : Fin n) :
    realPerpForm n i v ⟨Pi.single (Sum.inl j) (1 : ℝ),
      inl_single_mem_perp n i j⟩ = v.val (Sum.inr j) := by
  rw [realPerpForm_apply]
  simp [J, dotProduct, Matrix.one_apply]

private theorem realPerpForm_inr_single (v : realLinePerp n i) (j : Fin n)
    (hji : j ≠ i) :
    realPerpForm n i v ⟨Pi.single (Sum.inr j) (1 : ℝ),
      inr_single_mem_perp n i j hji⟩ = -v.val (Sum.inl j) := by
  rw [realPerpForm_apply]
  simp [J, dotProduct, Matrix.one_apply]

private theorem realPerpForm_radical (v : realLinePerp n i)
    (hv : ∀ w : realLinePerp n i, realPerpForm n i v w = 0) :
    v ∈ realLineInsidePerp n i := by
  have hr (j : Fin n) : v.val (Sum.inr j) = 0 := by
    have h := hv ⟨Pi.single (Sum.inl j) (1 : ℝ), inl_single_mem_perp n i j⟩
    rwa [realPerpForm_inl_single] at h
  have hl (j : Fin n) (hji : j ≠ i) : v.val (Sum.inl j) = 0 := by
    have h := hv ⟨Pi.single (Sum.inr j) (1 : ℝ),
      inr_single_mem_perp n i j hji⟩
    rw [realPerpForm_inr_single n i v j hji] at h
    exact neg_eq_zero.mp h
  have heq : v.val = v.val (Sum.inl i) • e₀ := by
    funext a
    rcases a with j | j
    · by_cases hji : j = i
      · subst j
        simp
      · simp [hji, hl j hji]
    · simp [hr j]
  apply Submodule.mem_span_singleton.mpr
  exact ⟨v.val (Sum.inl i), Subtype.ext heq.symm⟩

/-- The induced alternating form on the quotient is nondegenerate. -/
theorem realLeviQuotientForm_nondegenerate :
    (realLeviQuotientForm n i).Nondegenerate := by
  have hleft : (realLeviQuotientForm n i).SeparatingLeft := by
    intro x hx
    induction x using Quotient.inductionOn with
    | _ v =>
      change (Submodule.Quotient.mk v :
        (realLinePerp n i) ⧸ realLineInsidePerp n i) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      apply realPerpForm_radical n i v
      intro w
      have h := hx (⟦w⟧ : (realLinePerp n i) ⧸ realLineInsidePerp n i)
      change realPerpForm n i v w = 0 at h
      exact h
  refine ⟨hleft, ?_⟩
  intro y hy
  apply hleft y
  intro x
  have h := (realLeviQuotientForm_isAlt n i).neg_eq y x
  exact neg_eq_zero.mp (h.trans (hy x))

/-- Every element of the real line parabolic preserves the restricted form. -/
theorem realPerpForm_action (p : realLineParabolic n i)
    (v w : realLinePerp n i) :
    realPerpForm n i (realLinePerpAction n i p v)
      (realLinePerpAction n i p w) = realPerpForm n i v w := by
  rw [realPerpForm_apply, realPerpForm_apply]
  change dotProduct (p.val.val *ᵥ v.val)
      (J (Fin n) ℝ *ᵥ (p.val.val *ᵥ w.val)) =
    dotProduct v.val (J (Fin n) ℝ *ᵥ w.val)
  have hsymp := SymplecticGroup.mem_iff'.mp p.val.property
  calc
    _ = dotProduct v.val (p.val.val.transpose *ᵥ
          (J (Fin n) ℝ *ᵥ (p.val.val *ᵥ w.val))) := by
      rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = dotProduct v.val (J (Fin n) ℝ *ᵥ w.val) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hsymp]

/-- The action of the real line parabolic preserves the induced form on
the complementary quotient. -/
theorem realLeviQuotientForm_action (p : realLineParabolic n i)
    (v w : (realLinePerp n i) ⧸ realLineInsidePerp n i) :
    realLeviQuotientForm n i (realLeviQuotientAction n i p v)
      (realLeviQuotientAction n i p w) = realLeviQuotientForm n i v w := by
  induction v using Quotient.inductionOn with
  | _ v =>
    induction w using Quotient.inductionOn with
    | _ w =>
      change realLeviQuotientForm n i
          ⟦realLinePerpAction n i p v⟧ ⟦realLinePerpAction n i p w⟧ =
        realLeviQuotientForm n i ⟦v⟧ ⟦w⟧
      simpa only [realLeviQuotientForm_mk, realPerpForm_apply] using
        realPerpForm_action n i p v w

end ClassicalFPP.SplitSymplecticEnd
