import ClassicalFPP.SectionFourPlaneProjectiveActualDerivative
import ClassicalFPP.SectionFourPlaneProjectiveStringEquiv
import ClassicalFPP.SectionFourPlaneDiscreteSeriesUnitarity

/-! The projective-line and the prescribed two-string realizations have
the same differentiated action on the original real plane. -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix.Norms.Operator ComplexConjugate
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

private theorem planeMatrixParts_inverse_velocity (A : M) :
    let a : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) / 2 -
      Complex.I * ((A 0 1 + A 1 0 : ℝ) : ℂ) / 2
    let c : ℂ := Complex.I * ((A 0 1 - A 1 0 : ℝ) : ℂ) / 2
    planeMatrixLinearPart (-A) - conj (planeMatrixLinearPart (-A)) = 2 * c ∧
      planeMatrixAntilinearPart (-A) = -star a ∧
      -conj (planeMatrixAntilinearPart (-A)) = a := by
  intro a c
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    simp [a, c, planeMatrixLinearPart, planeMatrixAntilinearPart, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im] <;> ring

private theorem hasDerivAt_planeProjectiveStringBasis (X : 𝔤₂) (s : Bool) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ planeProjectiveFunctionRepresentation (lieGroupExp (I := I₂) (t • X))
      (planeProjectiveStringMap (planeDiscreteBasis s n)))
      (planeProjectiveStringMap (realLieAction (planeDiscreteActualLieAction 2) X
        (planeDiscreteBasis s n))) 0 := by
  let m := planeProjectiveStringIndex s n
  let N := LieGroups.unitsLieAlgebraEquiv X
  let A := -N
  let a : ℂ := ((N 0 0 - N 1 1 : ℝ) : ℂ) / 2 -
    Complex.I * ((N 0 1 + N 1 0 : ℝ) : ℂ) / 2
  let c : ℂ := Complex.I * ((N 0 1 - N 1 0 : ℝ) : ℂ) / 2
  have hm := hasDerivAt_comp_planeExp _ (contMDiff_planeProjectiveMode_orbit m) X
  rw [mfderiv_planeProjectiveMode] at hm
  rw [planeProjectiveStringMap_basis]
  change HasDerivAt
    (fun t ↦ planeProjectiveFunctionRepresentation (lieGroupExp (I := I₂) (t • X))
      ((n.factorial : ℂ) • planeProjectiveMode m)) _ 0
  rw [show (fun t : ℝ ↦ planeProjectiveFunctionRepresentation (lieGroupExp (I := I₂) (t • X))
      ((n.factorial : ℂ) • planeProjectiveMode m)) =
    (n.factorial : ℂ) • (fun t : ℝ ↦ planeProjectiveFunctionRepresentation
      (lieGroupExp (I := I₂) (t • X)) (planeProjectiveMode m)) from funext fun t ↦ map_smul _ _ _]
  refine (hm.const_smul (n.factorial : ℂ)).congr_deriv ?_
  obtain ⟨hα, hβ, hβ'⟩ := planeMatrixParts_inverse_velocity N
  change planeMatrixLinearPart A - conj (planeMatrixLinearPart A) = 2 * c at hα
  change planeMatrixAntilinearPart A = -star a at hβ
  change -conj (planeMatrixAntilinearPart A) = a at hβ'
  change (n.factorial : ℂ) • ((m : ℂ) • ((planeMatrixLinearPart A -
    conj (planeMatrixLinearPart A)) • planeProjectiveMode m + planeMatrixAntilinearPart A •
      planeProjectiveMode (m - 1) - conj (planeMatrixAntilinearPart A) • planeProjectiveMode (m + 1))) = _
  have hβc : conj (planeMatrixAntilinearPart A) = -a := neg_eq_iff_eq_neg.mp hβ'
  rw [hα, hβc, hβ, planeDiscrete_realLie_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    planeProjectiveStringMap_H, planeProjectiveStringMap_E, planeProjectiveStringMap_F]
  change _ = a • (((n.factorial : ℂ) * (m : ℂ)) • planeProjectiveMode (m + 1)) +
    star a • ((-(n.factorial : ℂ) * (m : ℂ)) • planeProjectiveMode (m - 1)) +
    c • (((n.factorial : ℂ) * (2 * (m : ℂ))) • planeProjectiveMode m)
  module

/-- The actual orbit differential on the entire two-string coefficient
is the prescribed real Lie algebra action of the degree-two discrete plane. -/
theorem hasDerivAt_planeProjectiveString (X : 𝔤₂) (v : planeDiscreteCarrier) :
    HasDerivAt (fun t : ℝ ↦ planeProjectiveFunctionRepresentation (lieGroupExp (I := I₂) (t • X))
      (planeProjectiveStringMap v))
      (planeProjectiveStringMap (realLieAction (planeDiscreteActualLieAction 2) X v)) 0 := by
  induction v using Finsupp.induction_linear with
  | zero =>
    simpa only [map_zero] using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : V)))
  | add v w hv hw =>
    simpa only [map_add, Pi.add_apply] using hv.fun_add hw
  | single j c =>
    obtain ⟨s, n⟩ := j
    rw [← Finsupp.smul_single_one (s,n) c]
    simpa only [planeDiscreteBasis, map_smul, Pi.smul_apply] using
      (hasDerivAt_planeProjectiveStringBasis X s n).fun_const_smul c

/-- Under the compact-finite identification the original Lie algebra
action equals the actual differential at the identity. -/
theorem planeProjectiveStringEquiv_realLie (X : 𝔤₂) (v : planeDiscreteCarrier) :
    mfderiv I₂ 𝓘(ℝ, V) (fun g : G ↦ planeProjectiveFunctionRepresentation g
      (planeProjectiveStringEquiv v).val) 1 X =
      (planeProjectiveStringEquiv (realLieAction (planeDiscreteActualLieAction 2) X v)).val := by
  have hf := contMDiff_planeProjective_orbit_of_compactFinite
    (planeProjectiveStringEquiv v).val (planeProjectiveStringEquiv v).property
  exact (hasDerivAt_comp_planeExp _ hf X).unique (hasDerivAt_planeProjectiveString X v)

end ClassicalFPP.SectionFour.RealPlane

