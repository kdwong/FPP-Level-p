import ClassicalFPP.SectionSixSpinSplitCharacter
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPlaneSubgroups
import Mathlib.Analysis.Complex.Trigonometric

/-! The full compact angular character of the actual half-determinant. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private theorem polarizedVector_action (n : ℕ) (z : (Fin n → ℂ) × (Fin n → ℂ))
    (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinPolarizationCliffordAction n (CliffordAlgebra.ι (spinPolarizationForm n) z) x =
      ExteriorAlgebra.ι ℂ z.1 * x + CliffordAlgebra.contractLeft (spinPolarizationContraction n z.2) x := by
  have hz : z = (z.1, 0) + (0, z.2) := by simp
  rw [hz, map_add, map_add, LinearMap.add_apply,
    spinPolarizationCliffordAction_creation, spinPolarizationCliffordAction_annihilator]
  simp only [LinearMap.mulLeft_apply, Prod.fst_add, Prod.snd_add, zero_add, add_zero]

private theorem polarizedVector_vacuum (n : ℕ) (z : (Fin n → ℂ) × (Fin n → ℂ)) :
    spinPolarizationCliffordAction n (CliffordAlgebra.ι (spinPolarizationForm n) z) 1 =
      ExteriorAlgebra.ι ℂ z.1 := by
  rw [polarizedVector_action, mul_one, CliffordAlgebra.contractLeft_one, add_zero]

private theorem realSpin_mem_unitary_of_vacuum (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : spinGroup (realUnitarySpinForm n d))
    (c c' : ℂ)
    (hc : spinPolarizationCliffordAction n (realSpinPolarizationUnits n d s :
      CliffordAlgebra (spinPolarizationForm n)) 1 = c • 1)
    (hc' : spinPolarizationCliffordAction n (realSpinPolarizationUnits n d s⁻¹ :
      CliffordAlgebra (spinPolarizationForm n)) 1 = c' • 1) :
    s ∈ realSpinUnitaryPullback n d := by
  have hpres (t : spinGroup (realUnitarySpinForm n d)) (z : ℂ)
      (hz : spinPolarizationCliffordAction n (realSpinPolarizationUnits n d t :
        CliffordAlgebra (spinPolarizationForm n)) 1 = z • 1) (w : Fin n → ℂ) :
      ∃ v : Fin n → ℂ,
        ((realSpinPolarizationUnits n d t)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) *
            CliffordAlgebra.ι (spinPolarizationForm n) (0, w) *
              (realSpinPolarizationUnits n d t : CliffordAlgebra (spinPolarizationForm n)) =
          CliffordAlgebra.ι (spinPolarizationForm n) (0, v) := by
    obtain ⟨x, hx⟩ := (complexSpinPolarization_bijective n d hd).2 (0, w)
    let y := complexSpinPolarization n d (Matrix.mulVec ((realSpinVectorMatrix n d t⁻¹ :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).map (algebraMap ℝ ℂ)) x)
    have he :
        ((realSpinPolarizationUnits n d t)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) *
            CliffordAlgebra.ι (spinPolarizationForm n) (0, w) *
              (realSpinPolarizationUnits n d t : CliffordAlgebra (spinPolarizationForm n)) =
          CliffordAlgebra.ι (spinPolarizationForm n) y := by
      have h := realSpinPolarization_conjugation n d t⁻¹ x
      simpa only [y, hx, map_inv, inv_inv] using h
    have hop := congrArg (fun a : CliffordAlgebra (spinPolarizationForm n) ↦ spinPolarizationCliffordAction n a 1) he
    simp only [map_mul, Module.End.mul_apply, hz, map_smul,
      spinPolarizationCliffordAction_annihilator, CliffordAlgebra.contractLeft_one,
      smul_zero, map_zero, polarizedVector_vacuum] at hop
    have hy : y.1 = 0 := (ExteriorAlgebra.ι_eq_zero_iff (R := ℂ) y.1).mp hop.symm
    refine ⟨y.2, ?_⟩
    rw [he, show y = (0, y.2) from Prod.ext hy rfl]
  have hsN : s ∈ realSpinPolarizationNormalizer n d := by
    change realSpinPolarizationUnits n d s ∈ cliffordAnnihilatorNormalizer n
    constructor
    · exact hpres s c hc
    · intro w
      simpa only [map_inv] using hpres s⁻¹ c' hc' w
  rw [← realSpinPolarizationNormalizer_eq_unitaryPullback n d hd]
  exact hsN

private def realSpinPlaneX (n : ℕ) (i : Fin n) : (Fin n ⊕ Fin n) → ℝ := Pi.single (.inl i) 1
private def realSpinPlaneY (n : ℕ) (i : Fin n) : (Fin n ⊕ Fin n) → ℝ := Pi.single (.inr i) 1

private theorem realSpinPlane_quadratic (n : ℕ) (d : Fin n → ℝ) (i : Fin n) :
    realUnitarySpinForm n d (realSpinPlaneX n i) = d i ∧
      realUnitarySpinForm n d (realSpinPlaneY n i) = d i := by
  constructor <;> simp [realUnitarySpinForm, realSpinPlaneX, realSpinPlaneY,
    QuadraticMap.weightedSumSquares_apply, Pi.single_apply, smul_eq_mul]

private theorem realSpinPlane_ortho (n : ℕ) (d : Fin n → ℝ) (i : Fin n) :
    (realUnitarySpinForm n d).IsOrtho (realSpinPlaneX n i) (realSpinPlaneY n i) := by
  rw [QuadraticMap.isOrtho_def]
  have h : QuadraticMap.polar (realUnitarySpinForm n d : ((Fin n ⊕ Fin n) → ℝ) → ℝ)
      (realSpinPlaneX n i) (realSpinPlaneY n i) = 0 := by
    rw [polar_weightedSumSquares_real]
    simp [realSpinPlaneX, realSpinPlaneY, Pi.single_apply]
  dsimp only [QuadraticMap.polar] at h
  linarith

private def realSpinExteriorClifford (n : ℕ) (d : Fin n → ℝ) :
    CliffordAlgebra (realUnitarySpinForm n d) →ₐ[ℝ]
      Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  ((spinPolarizationCliffordAction n).restrictScalars ℝ).comp (realSpinPolarizationClifford n d)

private theorem realSpinPlane_bivector_vacuum (n : ℕ) (d : Fin n → ℝ) (i : Fin n)
    (hi : d i ≠ 0) :
    realSpinExteriorClifford n d
        ((d i)⁻¹ • (CliffordAlgebra.ι (realUnitarySpinForm n d) (realSpinPlaneY n i) *
          CliffordAlgebra.ι (realUnitarySpinForm n d) (realSpinPlaneX n i))) 1 =
      (-Complex.I) • (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) := by
  let e : Fin n → ℂ := Pi.single i 1
  have hX : complexSpinPolarization n d (fun p ↦ (realSpinPlaneX n i p : ℂ)) =
      (e, (d i : ℂ) • e) := by
    apply Prod.ext <;> funext j <;> by_cases hj : j = i <;>
      simp [complexSpinPolarization, realSpinPlaneX, e, Pi.single_apply, hj]
  have hY : complexSpinPolarization n d (fun p ↦ (realSpinPlaneY n i p : ℂ)) =
      (Complex.I • e, (-Complex.I * (d i : ℂ)) • e) := by
    apply Prod.ext <;> funext j <;> by_cases hj : j = i <;>
      simp [complexSpinPolarization, realSpinPlaneY, e, Pi.single_apply, hj] <;> ring
  have hXa : realSpinExteriorClifford n d
      (CliffordAlgebra.ι (realUnitarySpinForm n d) (realSpinPlaneX n i)) 1 = ExteriorAlgebra.ι ℂ e := by
    change spinPolarizationCliffordAction n (realSpinPolarizationClifford n d
      (CliffordAlgebra.ι (realUnitarySpinForm n d) (realSpinPlaneX n i))) 1 = _
    rw [realSpinPolarizationClifford_ι, hX, polarizedVector_vacuum]
  rw [map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, hXa]
  change (d i)⁻¹ • spinPolarizationCliffordAction n
    (realSpinPolarizationClifford n d (CliffordAlgebra.ι (realUnitarySpinForm n d) (realSpinPlaneY n i)))
      (ExteriorAlgebra.ι ℂ e) = _
  rw [realSpinPolarizationClifford_ι, hY, polarizedVector_action, map_smul, smul_mul_assoc,
    ExteriorAlgebra.ι_sq_zero, smul_zero, zero_add, CliffordAlgebra.contractLeft_ι,
    spinPolarizationContraction_apply]
  have he : (∑ j, (((-Complex.I * (d i : ℂ)) • e) j) * e j) = -Complex.I * (d i : ℂ) := by
    simp [e, Pi.single_apply]
  rw [he, Algebra.algebraMap_eq_smul_one, ← smul_assoc]
  change ((((d i)⁻¹ : ℝ) : ℂ) * (-Complex.I * (d i : ℂ))) • (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) = _
  congr 1
  rw [Complex.ofReal_inv]
  have hiC : (d i : ℂ) ≠ 0 := by exact_mod_cast hi
  field_simp

section CoordinateCircle
variable (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1)
  [TopologicalSpace (CliffordAlgebra (realUnitarySpinForm n d))]
  [IsModuleTopology ℝ (CliffordAlgebra (realUnitarySpinForm n d))]

theorem exists_realSpinUnitaryCoordinateCircle (i : Fin n) :
    ∃ r : Multiplicative ℝ →* realSpinUnitaryPullback n d,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧
      (∀ t : ℝ, ((r (Multiplicative.ofAdd t)).val : CliffordAlgebra (realUnitarySpinForm n d)) =
        Real.cos t • (1 : CliffordAlgebra (realUnitarySpinForm n d)) +
          Real.sin t • ((d i)⁻¹ • (CliffordAlgebra.ι (realUnitarySpinForm n d) (realSpinPlaneY n i) *
            CliffordAlgebra.ι (realUnitarySpinForm n d) (realSpinPlaneX n i)))) ∧
      ∀ t : ℝ, (realSpinHalfDeterminant n d hd (r (Multiplicative.ofAdd t)) : ℂ) =
        Complex.exp ((t : ℂ) * Complex.I) := by
  have hi : d i ≠ 0 := by intro h; have h' := hd i; norm_num [h] at h'
  obtain ⟨r, hrcont, hr⟩ := exists_spinCircularSubgroup (realUnitarySpinForm n d)
    (realSpinPlaneX n i) (realSpinPlaneY n i)
    (by rw [(realSpinPlane_quadratic n d i).1]; exact hi)
    ((realSpinPlane_quadratic n d i).2.trans (realSpinPlane_quadratic n d i).1.symm)
    (realSpinPlane_ortho n d i)
  have hscalar (t : ℝ) : realSpinExteriorClifford n d
      (r (Multiplicative.ofAdd t) : CliffordAlgebra (realUnitarySpinForm n d)) 1 =
        Complex.exp (-(t : ℂ) * Complex.I) • (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) := by
    rw [hr, (realSpinPlane_quadratic n d i).1, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      realSpinPlane_bivector_vacuum n d i hi]
    have h1 : realSpinExteriorClifford n d (1 : CliffordAlgebra (realUnitarySpinForm n d)) =
        (1 : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))) := map_one _
    rw [h1, Module.End.one_apply]
    rw [← Complex.cos_sub_sin_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change (Real.cos t : ℂ) • (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) +
      (Real.sin t : ℂ) • ((-Complex.I) • 1) = _
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hmem (t : ℝ) : r (Multiplicative.ofAdd t) ∈ realSpinUnitaryPullback n d := by
    apply realSpin_mem_unitary_of_vacuum n d hd _
      (Complex.exp (-(t : ℂ) * Complex.I)) (Complex.exp (-((-t : ℝ) : ℂ) * Complex.I))
    · exact hscalar t
    · have h := hscalar (-t)
      change realSpinExteriorClifford n d
        ((r (Multiplicative.ofAdd t))⁻¹ : spinGroup (realUnitarySpinForm n d)) 1 = _
      simpa only [show Multiplicative.ofAdd (-t) = (Multiplicative.ofAdd t)⁻¹ from rfl, map_inv] using h
  let R : Multiplicative ℝ →* realSpinUnitaryPullback n d :=
    { toFun t := ⟨r t, hmem t.toAdd⟩
      map_one' := Subtype.ext (map_one r)
      map_mul' s t := Subtype.ext (map_mul r s t) }
  refine ⟨R, hrcont.subtype_mk _, ?_, ?_⟩
  · intro t
    change (r (Multiplicative.ofAdd t) : CliffordAlgebra (realUnitarySpinForm n d)) = _
    simpa only [(realSpinPlane_quadratic n d i).1] using hr t
  · intro t
    have hω := realSpinUnitary_exterior_action n d hd (R (Multiplicative.ofAdd t)) 1
    have hE : ExteriorAlgebra.map (Matrix.toLin'
        ((realSpinUnitaryProjection n d (R (Multiplicative.ofAdd t))).val : Matrix (Fin n) (Fin n) ℂ))
          (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) = 1 := map_one _
    rw [hE] at hω
    have hs := hscalar t
    change spinPolarizationCliffordAction n (realSpinPolarizationUnits n d
      (R (Multiplicative.ofAdd t)).val : CliffordAlgebra (spinPolarizationForm n)) 1 = _ at hs
    rw [hs] at hω
    have he : (realSpinUnitaryVacuumCharacter n d hd (R (Multiplicative.ofAdd t)) : ℂ) =
        Complex.exp (-(t : ℂ) * Complex.I) := by
      apply (algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))).injective
      simpa only [Algebra.algebraMap_eq_smul_one] using hω.symm
    change (realSpinUnitaryVacuumCharacter n d hd (R (Multiplicative.ofAdd t)) : ℂ)⁻¹ = _
    rw [he, ← Complex.exp_neg]
    congr 1
    ring

def realSpinUnitaryCoordinateCircle (i : Fin n) : Multiplicative ℝ →* realSpinUnitaryPullback n d :=
  Classical.choose (exists_realSpinUnitaryCoordinateCircle n d hd i)

theorem realSpinUnitaryCoordinateCircle_halfDeterminant (i : Fin n) (t : ℝ) :
    (realSpinHalfDeterminant n d hd (realSpinUnitaryCoordinateCircle n d hd i (Multiplicative.ofAdd t)) : ℂ) =
      Complex.exp ((t : ℂ) * Complex.I) :=
  (Classical.choose_spec (exists_realSpinUnitaryCoordinateCircle n d hd i)).2.2 t

theorem realSpinUnitaryCoordinateCircle_pi (i : Fin n) :
    ((realSpinUnitaryCoordinateCircle n d hd i (Multiplicative.ofAdd Real.pi)).val :
      CliffordAlgebra (realUnitarySpinForm n d)) = -1 := by
  have h := (Classical.choose_spec (exists_realSpinUnitaryCoordinateCircle n d hd i)).2.1 Real.pi
  simpa only [realSpinUnitaryCoordinateCircle, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero] using h

/-- Ordered lifts of the compact coordinate circles in the original Spin group. -/
def realSpinCompactTorusLift (t : Fin n → ℝ) : realSpinUnitaryPullback n d :=
  ((List.finRange n).map fun i ↦ realSpinUnitaryCoordinateCircle n d hd i (Multiplicative.ofAdd (t i))).prod

theorem realSpinHalfDeterminant_compactTorus (t : Fin n → ℝ) :
    (realSpinHalfDeterminant n d hd (realSpinCompactTorusLift n d hd t) : ℂ) =
      Complex.exp (((∑ i, t i : ℝ) : ℂ) * Complex.I) := by
  have hlist (l : List (Fin n)) :
      (realSpinHalfDeterminant n d hd
        ((l.map fun i ↦ realSpinUnitaryCoordinateCircle n d hd i (Multiplicative.ofAdd (t i))).prod) : ℂ) =
          Complex.exp ((l.map fun i ↦ (t i : ℂ) * Complex.I).sum) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, Units.val_mul,
        realSpinUnitaryCoordinateCircle_halfDeterminant, List.sum_cons, Complex.exp_add, ih]
  change (realSpinHalfDeterminant n d hd
    (((List.finRange n).map fun i ↦ realSpinUnitaryCoordinateCircle n d hd i (Multiplicative.ofAdd (t i))).prod) : ℂ) = _
  rw [hlist]
  congr 1
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, id_eq]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]

theorem realSpinHalfDeterminant_untwist_inducing_character
    (L : Subgroup (realSpinUnitaryPullback n d))
    (angular : Submodule ℝ (Fin n → ℝ))
    (hT : ∀ t : angular, realSpinCompactTorusLift n d hd t ∈ L)
    (ψ : L →* ℂˣ) (m : Fin n → ℤ)
    (hψ : ∀ t : angular,
      (ψ ⟨realSpinCompactTorusLift n d hd t, hT t⟩ : ℂ) =
        Complex.exp ((∑ i, (2 * (m i : ℂ) + 1) * (t.val i : ℂ)) * Complex.I))
    : (∀ t : angular,
        ((ψ * ((realSpinHalfDeterminant n d hd).comp L.subtype)⁻¹)
          ⟨realSpinCompactTorusLift n d hd t, hT t⟩ : ℂ) =
            Complex.exp ((∑ i, (2 * (m i : ℂ)) * (t.val i : ℂ)) * Complex.I)) ∧
      ∀ (S : (Matrix (Fin n) (Fin n) ℂ)ˣ) (r : Fin n → Fin n) (hr : Function.Involutive r)
        (s : realSpinPositiveSplitPullback n d S r)
        (hs : s ∈ connectedComponent (1 : realSpinPositiveSplitPullback n d S r))
        (hL : s.val ∈ L),
        ((ψ * ((realSpinHalfDeterminant n d hd).comp L.subtype)⁻¹) ⟨s.val, hL⟩ : ℂ) =
          (ψ ⟨s.val, hL⟩ : ℂ) := by
  constructor
  · intro t
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    change (ψ ⟨realSpinCompactTorusLift n d hd t, hT t⟩ : ℂ) *
      (realSpinHalfDeterminant n d hd (realSpinCompactTorusLift n d hd t) : ℂ)⁻¹ = _
    rw [hψ, realSpinHalfDeterminant_compactTorus, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
    ring
  · intro S r hr s hs hL
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    change (ψ ⟨s.val, hL⟩ : ℂ) * (realSpinHalfDeterminant n d hd s.val : ℂ)⁻¹ = _
    rw [realSpinHalfDeterminant_connected_positive_split n d hd S r hr s hs, inv_one, mul_one]

end CoordinateCircle
end ClassicalFPP.SectionSix
