import ClassicalFPP.RetainedSmoothLocallyFiniteDifferential
import ClassicalFPP.SectionFourPlaneDiscreteSeriesRotationTangent
import ClassicalFPP.SectionFourPlaneDiscreteSeriesSmoothSum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-! Differentiation of the two orthogonal-plane circle characters. -/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance planeDiscreteRealModule : Module ℝ planeDiscreteCarrier :=
  Module.restrictScalars ℝ ℂ _

private local instance planeDiscreteScalarTower : IsScalarTower ℝ ℂ planeDiscreteCarrier :=
  IsScalarTower.restrictScalars ℝ ℂ _

private theorem positive_circle_scalar_exp (m : ℕ) (t : ℝ) :
    (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ m) =
      Complex.exp ((m : ℂ) * Complex.I * (t : ℂ)) := by
  calc
    _ = (Complex.exp ((t : ℂ) * Complex.I)) ^ m := by
      rw [Complex.exp_ofReal_mul_I]
      ring
    _ = Complex.exp ((m : ℂ) * ((t : ℂ) * Complex.I)) :=
      (Complex.exp_nat_mul _ m).symm
    _ = _ := by congr 1; ring

private theorem negative_circle_scalar_exp (m : ℕ) (t : ℝ) :
    (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ m) =
      Complex.exp (-(m : ℂ) * Complex.I * (t : ℂ)) := by
  have hbase : (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  calc
    _ = (Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) ^ m := by rw [hbase]
    _ = Complex.exp ((m : ℂ) * (((-t : ℝ) : ℂ) * Complex.I)) :=
      (Complex.exp_nat_mul _ m).symm
    _ = _ := by congr 1; push_cast; ring

/-- The two strings are exponential weight vectors for the actual circle action. -/
theorem planeDiscreteCompactAction_circle_exp
    (k : ℕ) (hk : 0 < k) (s : Bool) (n : ℕ) (t : ℝ) :
    planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)
      (planeDiscreteBasis s n) =
      Complex.exp (planeDiscreteWeight k s n * Complex.I * (t : ℂ)) •
        planeDiscreteBasis s n := by
  cases s with
  | false =>
      rw [planeDiscreteCompactAction_negative_circle]
      congr 1
      rw [negative_circle_scalar_exp]
      congr 1
      simp [planeDiscreteWeight]
  | true =>
      rw [planeDiscreteCompactAction_positive_circle]
      congr 1
      rw [positive_circle_scalar_exp]
      congr 1
      simp [planeDiscreteWeight]

/-- The actual differential of the compact action has the expected value on
each weight vector. -/
theorem planeDiscreteCompactDifferential_basis
    (k : ℕ) (hk : 0 < k) (s : Bool) (n : ℕ) :
    smoothLocallyFiniteDifferential
        (planeDiscreteCompactAction_smoothLocallyFinite k hk)
        planeOriginalCircleTangent (planeDiscreteBasis s n) =
      (planeDiscreteWeight k s n * Complex.I) • planeDiscreteBasis s n := by
  let hρ := planeDiscreteCompactAction_smoothLocallyFinite k hk
  obtain ⟨S, hv, hS, hs⟩ := hρ (planeDiscreteBasis s n)
  let := hS
  let v : S.toSubmodule := ⟨planeDiscreteBasis s n, hv⟩
  let e := (Module.finBasis ℂ S.toSubmodule).equivFun
  have horbit (t : ℝ) :
      S.toRepresentation (planeDiscreteCircleRotation t) v =
        Complex.exp (planeDiscreteWeight k s n * Complex.I * (t : ℂ)) • v := by
    apply Subtype.ext
    exact planeDiscreteCompactAction_circle_exp k hk s n t
  have hd := orbit_hasDerivAt_zero hS S.toRepresentation hs e
    planeDiscreteCircleRotation planeDiscreteCircleRotation_smooth
    planeDiscreteCircleRotation_zero v
  have hfun :
      (fun t : ℝ => e (S.toRepresentation (planeDiscreteCircleRotation t) v)) =
        fun t : ℝ =>
          Complex.exp (planeDiscreteWeight k s n * Complex.I * (t : ℂ)) • e v := by
    funext t
    rw [horbit, map_smul]
  rw [hfun] at hd
  have hscalar :
      HasDerivAt
        (fun t : ℝ => Complex.exp
          (planeDiscreteWeight k s n * Complex.I * (t : ℂ)))
        (planeDiscreteWeight k s n * Complex.I) 0 := by
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasDerivAt
    simpa using ((hc.const_mul (planeDiscreteWeight k s n * Complex.I)).cexp)
  have hfinite :
      finiteOrbitDerivative hS S.toRepresentation v
          (rootCompactGenerator (I := 𝓘(ℝ, planeOriginalPlaneCompactModel))
            planeDiscreteCircleRotation planeDiscreteCircleRotation_zero) =
        (planeDiscreteWeight k s n * Complex.I) • v := by
    apply e.injective
    rw [map_smul]
    exact hd.unique (hscalar.smul_const (e v))
  rw [planeDiscreteCircleRotation_tangent] at hfinite
  have hglobal := smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hs
    planeOriginalCircleTangent v
  rw [finiteRepresentationDifferential_apply, hfinite] at hglobal
  simpa [v] using hglobal

/-- The actual circle differential equals the candidate compact Lie action
on the entire two-string space. -/
theorem planeDiscreteCompactDifferential_circleTangent
    (k : ℕ) (hk : 0 < k) :
    smoothLocallyFiniteDifferential
        (planeDiscreteCompactAction_smoothLocallyFinite k hk)
        planeOriginalCircleTangent = Complex.I • planeDiscreteH k := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  let D := smoothLocallyFiniteDifferential
    (planeDiscreteCompactAction_smoothLocallyFinite k hk) planeOriginalCircleTangent
  have hb : D (planeDiscreteBasis s n) =
      (Complex.I • planeDiscreteH k) (planeDiscreteBasis s n) := by
    calc
      D (planeDiscreteBasis s n) =
          (planeDiscreteWeight k s n * Complex.I) • planeDiscreteBasis s n :=
        planeDiscreteCompactDifferential_basis k hk s n
      _ = (Complex.I • planeDiscreteH k) (planeDiscreteBasis s n) := by
        rw [LinearMap.smul_apply, planeDiscreteH_basis, smul_smul]
        congr 1
        exact mul_comm _ _
  change D (Finsupp.single (s, n) c) =
    (Complex.I • planeDiscreteH k) (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  change c • D (planeDiscreteBasis s n) =
    c • (Complex.I • planeDiscreteH k) (planeDiscreteBasis s n)
  rw [hb]

/-- The actual compact differential agrees with the candidate Lie action
on every tangent vector of the orthogonal plane. -/
theorem planeDiscreteCompactDifferential_allTangents
    (k : ℕ) (hk : 0 < k)
    (X : GroupLieAlgebra
      𝓘(ℝ, planeOriginalPlaneCompactModel) planeOriginalPlaneCompact) :
    smoothLocallyFiniteDifferential
        (planeDiscreteCompactAction_smoothLocallyFinite k hk) X =
      planeDiscreteActualLieAction k
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
          (I := 𝓘(ℝ, planeOriginalPlaneCompactModel))
          (J := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          planeOriginalPlaneCompact.subtype X) := by
  obtain ⟨a, rfl⟩ := planeOriginalCircleTangent_spans X
  let j := LieGroups.homLieDifferential
    (I := 𝓘(ℝ, planeOriginalPlaneCompactModel))
    (J := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    planeOriginalPlaneCompact.subtype
  calc
    smoothLocallyFiniteDifferential
        (planeDiscreteCompactAction_smoothLocallyFinite k hk)
        (a • planeOriginalCircleTangent) =
      a • smoothLocallyFiniteDifferential
        (planeDiscreteCompactAction_smoothLocallyFinite k hk)
        planeOriginalCircleTangent := by rw [map_smul]
    _ = a • planeDiscreteActualLieAction k
        (1 ⊗ₜ[ℝ] j planeOriginalCircleTangent) := by
      rw [planeDiscreteCompactDifferential_circleTangent,
        planeDiscreteActualLieAction_circleTangent]
    _ = planeDiscreteActualLieAction k
        (1 ⊗ₜ[ℝ] j (a • planeOriginalCircleTangent)) := by
      rw [map_smul, TensorProduct.tmul_smul]
      exact (LinearMap.map_smul_of_tower (planeDiscreteActualLieAction k).toLinearMap
        a (1 ⊗ₜ[ℝ] j planeOriginalCircleTangent)).symm

/-- On every smooth finite-dimensional invariant subspace, the orbit
derivative agrees with the candidate action of the compact tangent. -/
theorem planeDiscreteCompactDifferential_finiteSubrepresentation
    (k : ℕ) (hk : 0 < k)
    (S : Subrepresentation (planeDiscreteCompactAction k hk))
    (hS : Module.Finite ℂ S.toSubmodule)
    (hs : @IsSmoothFiniteRepresentation
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact S.toSubmodule
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance inferInstance inferInstance
      hS S.toRepresentation)
    (v : S.toSubmodule)
    (X : GroupLieAlgebra
      𝓘(ℝ, planeOriginalPlaneCompactModel) planeOriginalPlaneCompact) :
    S.toSubmodule.subtype
        (finiteOrbitDerivative (I := 𝓘(ℝ, planeOriginalPlaneCompactModel))
          hS S.toRepresentation v X) =
      planeDiscreteActualLieAction k
        (1 ⊗ₜ[ℝ] (mfderiv
          𝓘(ℝ, planeOriginalPlaneCompactModel)
          𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          planeOriginalPlaneCompact.subtype 1 X)) (v : planeDiscreteCarrier) := by
  calc
    _ = smoothLocallyFiniteDifferential
          (planeDiscreteCompactAction_smoothLocallyFinite k hk) X
            (v : planeDiscreteCarrier) := by
      exact (smoothLocallyFiniteDifferential_apply_of_mem
        (planeDiscreteCompactAction_smoothLocallyFinite k hk) S hS hs X v).symm
    _ = _ := congrArg (fun T : Module.End ℂ planeDiscreteCarrier => T (v : planeDiscreteCarrier))
      (planeDiscreteCompactDifferential_allTangents k hk X)

end ClassicalFPP.SectionFour.RealPlane
