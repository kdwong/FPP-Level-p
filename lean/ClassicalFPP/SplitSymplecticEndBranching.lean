import ClassicalFPP.SplitSymplecticEndTensorAction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open MvPolynomial
open scoped BigOperators Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The identity on the complementary coordinates, the central element of
the derived Levi's compact general linear algebra. -/
def offLineIdentity (i : I) : Matrix I I ℂ := 1 - Matrix.single i i 1

def endFiberWeight (A : ℂ) (_i : I) : ℂ := A * ((Fintype.card I : ℂ) - 1)

/-- The defining representation with the common determinant twist. -/
def determinantDefiningEnd (A : ℂ) (M : Matrix I I ℂ) : Module.End ℂ (I → ℂ) :=
  (A * M.trace) • LinearMap.id + Matrix.toLin' M

theorem offLineIdentity_trace (i : I) :
    (offLineIdentity i).trace = (Fintype.card I : ℂ) - 1 := by
  simp [offLineIdentity, Matrix.trace_sub]

theorem offLineIdentity_mulVec (i : I) (v : I → ℂ) (j : I) :
    (offLineIdentity i *ᵥ v) j = if j = i then 0 else v j := by
  simp only [offLineIdentity, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq,
    one_mul, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h : j = i <;> simp [h]

theorem determinantDefiningEnd_offLine (A : ℂ) (i : I) (v : I → ℂ) (j : I) :
    determinantDefiningEnd A (offLineIdentity i) v j =
      endFiberWeight A i * v j + (if j = i then 0 else v j) := by
  simp only [determinantDefiningEnd, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Matrix.toLin'_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    offLineIdentity_trace, offLineIdentity_mulVec, endFiberWeight]

theorem determinantDualEnd_offLine (A : ℂ) (i : I) (v : I → ℂ) (j : I) :
    determinantDualEnd A (offLineIdentity i) v j =
      endFiberWeight A i * v j - (if j = i then 0 else v j) := by
  have ht : (offLineIdentity i).transpose = offLineIdentity i := by
    simp [offLineIdentity, Matrix.transpose_sub, Matrix.transpose_single]
  simp only [determinantDualEnd, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Matrix.toLin'_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ht, offLineIdentity_trace, offLineIdentity_mulVec, endFiberWeight]

omit [Fintype I] in
private theorem kernel_eq_active_line (T : Module.End ℂ (I → ℂ)) (c ε : ℂ) (hε : ε ≠ 0) (i : I)
    (hT : ∀ v j, T v j = c * v j + ε * (if j = i then 0 else v j)) :
    (T - c • LinearMap.id).ker = Submodule.span ℂ {Pi.single i 1} := by
  apply Submodule.ext
  intro v
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Submodule.mem_span_singleton, sub_eq_zero]
  constructor
  · intro hv
    refine ⟨v i, ?_⟩
    funext j
    by_cases h : j = i
    · subst j; simp
    · have hj := congrFun hv j
      rw [hT] at hj
      simp only [Pi.smul_apply, smul_eq_mul, if_neg h] at hj
      have hz : ε * v j = 0 := by linear_combination hj
      have hvj := (mul_eq_zero.mp hz).resolve_left hε
      simp [h, hvj]
  · rintro ⟨r, rfl⟩
    funext j
    rw [hT]
    by_cases h : j = i <;> simp [Pi.smul_apply, h]

/-- The lowest inducing fibre occurs on exactly the active coordinate line
in the target of the symplectic end transition. -/
theorem end_target_fiber (A : ℂ) (i : I) :
    (determinantDefiningEnd A (offLineIdentity i) - endFiberWeight A i • LinearMap.id).ker =
      Submodule.span ℂ {Pi.single i 1} :=
  kernel_eq_active_line _ _ 1 one_ne_zero i fun v j => by
    simpa only [one_mul] using determinantDefiningEnd_offLine A i v j

theorem end_source_fiber (A : ℂ) (i : I) :
    (determinantDualEnd A (offLineIdentity i) - endFiberWeight A i • LinearMap.id).ker =
      Submodule.span ℂ {Pi.single i 1} :=
  kernel_eq_active_line _ _ (-1) (neg_ne_zero.mpr one_ne_zero) i fun v j => by
    simpa only [neg_one_mul, sub_eq_add_neg] using determinantDualEnd_offLine A i v j

theorem end_fiber_dimensions (A : ℂ) (i : I) :
    Module.finrank ℂ
      (determinantDefiningEnd A (offLineIdentity i) - endFiberWeight A i • LinearMap.id).ker = 1 ∧
    Module.finrank ℂ
      (determinantDualEnd A (offLineIdentity i) - endFiberWeight A i • LinearMap.id).ker = 1 := by
  rw [end_target_fiber, end_source_fiber]
  have hn : (Pi.single i (1 : ℂ) : I → ℂ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  exact ⟨finrank_span_singleton hn, finrank_span_singleton hn⟩

/-- On the complementary symmetric square, the central element has weight two. -/
theorem definingDerivation_offLine_quadratic (i : I) (p : MvPolynomial I ℂ)
    (hp : p.IsHomogeneous 2) (hi : pderiv i p = 0) :
    definingDerivation (offLineIdentity i) p = 2 * p := by
  have hE : definingDerivation (1 : Matrix I I ℂ) p = 2 * p := by
    rw [definingDerivation_eq_sum]
    change Derivation.coeFnAddMonoidHom
      (∑ a, linearPolynomial ((1 : Matrix I I ℂ) *ᵥ Pi.single a 1) • pderiv a) p = _
    rw [map_sum]
    simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Matrix.one_mulVec,
      linearPolynomial_basis, Derivation.smul_apply, smul_eq_mul]
    simpa [nsmul_eq_mul] using hp.sum_X_mul_pderiv
  have hD : definingDerivation (offLineIdentity i) =
      definingDerivation (1 : Matrix I I ℂ) - definingDerivation (Matrix.single i i 1) :=
    definingPolynomialAction.map_sub _ _
  rw [hD, Derivation.sub_apply, definingDerivation_matrixUnit, Derivation.smul_apply,
    hi, smul_zero, sub_zero]
  exact hE

theorem end_derived_fiber_weight (A : ℂ) (i : I) (p : MvPolynomial I ℂ)
    (hp : p.IsHomogeneous 2) (hi : pderiv i p = 0) :
    C (endFiberWeight A i) * p + definingDerivation (offLineIdentity i) p =
      C (endFiberWeight A i + 2) * p := by
  rw [definingDerivation_offLine_quadratic i p hp hi]
  simp only [map_add, map_ofNat]
  ring

/-- The derived-Levi fibre of weight $Am+2$ is absent from the target,
whose two central weights are $Am$ and $Am+1$. -/
theorem end_target_excludes_derived_fiber (A : ℂ) (i : I) (v : I → ℂ)
    (h : determinantDefiningEnd A (offLineIdentity i) v = (endFiberWeight A i + 2) • v) : v = 0 := by
  funext j
  change v j = 0
  have hj := congrFun h j
  rw [determinantDefiningEnd_offLine] at hj
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  by_cases he : j = i
  · rw [if_pos he] at hj
    linear_combination -(1 / 2 : ℂ) * hj
  · rw [if_neg he] at hj
    linear_combination -hj

end ClassicalFPP.SplitSymplecticEnd
