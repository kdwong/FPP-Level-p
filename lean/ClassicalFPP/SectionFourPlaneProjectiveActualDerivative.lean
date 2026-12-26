import ClassicalFPP.SectionFourPlaneProjectiveModeDifferential
import ClassicalFPP.SectionFourPlaneProjectiveModeOrbits
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LieGroups.LinearLieAlgebra

/-! The orbit differential of the original general linear group on the
projective-line coefficient. -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "I₂" => 𝓘(ℝ, M)
local notation "𝔤₂" => GroupLieAlgebra I₂ G
local notation "V" => planeBasedEvenFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : CompleteSpace M := FiniteDimensional.complete ℝ M
private local instance : ChartedSpace M G := Units.instChartedSpace

/-- The complex-linear coefficient of the real matrix $M$ in the
coordinate $x+iy$. -/
def planeMatrixLinearPart (A : M) : ℂ :=
  ⟨(A 0 0 + A 1 1) / 2, (A 1 0 - A 0 1) / 2⟩

/-- The conjugate-linear coefficient of the real matrix $M$ in the
coordinate $x+iy$. -/
def planeMatrixAntilinearPart (A : M) : ℂ :=
  ⟨(A 0 0 - A 1 1) / 2, (A 1 0 + A 0 1) / 2⟩

theorem planeMatrixOperator_eq_parts (A : M) (z : ℂ) :
    planeMatrixOperator A z = planeMatrixLinearPart A * z + planeMatrixAntilinearPart A * conj z := by
  change Matrix.toLinAlgEquiv Complex.basisOneI A z = _
  rw [Matrix.toLinAlgEquiv_apply, Fin.sum_univ_two]
  have h (i : Fin 2) :
      (A *ᵥ Complex.basisOneI.repr z) i = A i 0 * z.re + A i 1 * z.im := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.coe_basisOneI_repr]
  simp only [h, Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Complex.ext <;>
    simp [planeMatrixLinearPart, planeMatrixAntilinearPart, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im] <;> ring

private theorem contMDiff_planeExp (X : 𝔤₂) :
    ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ (fun t : ℝ ↦ lieGroupExp (I := I₂) (t • X)) :=
  contMDiff_lieGroupExp.comp (contDiff_id.smul contDiff_const).contMDiff

/-- The derivative along the exponential curve of a smooth function on
the plane matrix group is its differential at the identity applied to
the specified tangent. -/
theorem hasDerivAt_comp_planeExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G → E) (hf : ContMDiff I₂ 𝓘(ℝ, E) ∞ f) (X : 𝔤₂) :
    HasDerivAt (fun t : ℝ ↦ f (lieGroupExp (I := I₂) (t • X)))
      (mfderiv I₂ 𝓘(ℝ, E) f 1 X) 0 := by
  let γ (t : ℝ) : G := lieGroupExp (I := I₂) (t • X)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ γ := contMDiff_planeExp X
  have h0 : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hc := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := 𝓘(ℝ, E))
    (f := γ) (g := f) 0 (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)) h0 (1 : ℝ)
  rw [mfderiv_lieGroupExp_smul_zero X, mfderiv_eq_fderiv] at hc
  change deriv (f ∘ γ) 0 = mfderiv I₂ 𝓘(ℝ, E) f 1 X at hc
  have hs : ContDiff ℝ ∞ (f ∘ γ) := contMDiff_iff_contDiff.mp (hf.comp hγ)
  exact (((hs.differentiable (by simp)) (0 : ℝ)).hasDerivAt).congr_deriv hc

private theorem hasDerivAt_planeExp_val (X : 𝔤₂) :
    HasDerivAt (fun t : ℝ ↦ (lieGroupExp (I := I₂) (t • X) : G).val)
      (LieGroups.unitsLieAlgebraEquiv X) 0 := by
  refine (hasDerivAt_comp_planeExp (Units.val : G → M) Units.contMDiff_val X).congr_deriv ?_
  rw [LieGroups.unitsLieAlgebraEquiv_apply]
  exact (DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M)) X).symm

private theorem hasDerivAt_planeInverseExp_apply (X : 𝔤₂) (u : Circle) :
    HasDerivAt (fun t : ℝ ↦ planeRealLinear (lieGroupExp (I := I₂) (t • X) : G)⁻¹ u)
      (planeMatrixOperator (-LieGroups.unitsLieAlgebraEquiv X) (u : ℂ)) 0 := by
  let L : M →L[ℝ] ℂ := (ContinuousLinearMap.apply ℝ ℂ (u : ℂ)).comp planeMatrixOperator
  have hv := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_planeExp_val (-X))
  rw [map_neg] at hv
  apply hv.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · intro t
    change planeRealLinear (lieGroupExp (I := I₂) (t • X) : G)⁻¹ u =
      planeMatrixOperator (lieGroupExp (I := I₂) (t • -X) : G).val u
    rw [smul_neg, lieGroupExp_neg, planeMatrixOperator_apply_matrix]

/-- The orbit differential at the identity on the mode of exponent $2m$
is given by the two coefficients of the inverse matrix velocity. -/
theorem mfderiv_planeProjectiveMode (X : 𝔤₂) (m : ℤ) :
    let A := -LieGroups.unitsLieAlgebraEquiv X
    let α := planeMatrixLinearPart A
    let β := planeMatrixAntilinearPart A
    mfderiv I₂ 𝓘(ℝ, V)
      (fun g : G ↦ planeProjectiveFunctionRepresentation g (planeProjectiveMode m)) 1 X =
      (m : ℂ) • ((α - conj α) • planeProjectiveMode m + β • planeProjectiveMode (m - 1) -
        conj β • planeProjectiveMode (m + 1)) := by
  intro A α β
  let γ (t : ℝ) : G := lieGroupExp (I := I₂) (t • X)
  let f (g : G) : V := planeProjectiveFunctionRepresentation g (planeProjectiveMode m)
  have h0 : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hf : ContMDiff I₂ 𝓘(ℝ, V) ∞ f := contMDiff_planeProjectiveMode_orbit m
  change mfderiv I₂ 𝓘(ℝ, V) f 1 X = _
  apply Subtype.ext
  ext u
  let L := ((ContinuousMap.evalCLM ℂ u).comp (V).subtypeL).restrictScalars ℝ
  have he := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_comp_planeExp f hf X)
  have hp (v : Circle) : HasDerivAt (fun t ↦ planeRealLinear (γ t)⁻¹ v)
      (α * (v : ℂ) + β * conj (v : ℂ)) 0 := by
    simpa only [A, α, β, planeMatrixOperator_eq_parts] using hasDerivAt_planeInverseExp_apply X v
  exact he.unique (hasDerivAt_planeProjectiveMode_eval m γ h0 α β hp u)

end ClassicalFPP.SectionFour.RealPlane

