import ClassicalFPP.SectionSixRealSpinLift

/-! The determinant-square-root coordinates of the actual original
unitary Spin pullback. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem polarizedCliffordLift_mem_annihilatorNormalizer (n : ℕ)
    (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ) :
    polarizedCliffordLift n A z ∈ cliffordAnnihilatorNormalizer n := by
  let S := polarizedCliffordLift n A z
  constructor
  · intro w
    obtain ⟨e, he⟩ := spinPolarizationContraction_surjective n
      ((spinPolarizationContraction n w).comp (Matrix.toLin' A.val))
    have hw : spinPolarizationContraction n w =
        (spinPolarizationContraction n e).comp (Matrix.toLin' (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val) := by
      rw [he, LinearMap.comp_assoc, ← Matrix.toLin'_mul, Units.mul_inv,
        Matrix.toLin'_one, LinearMap.comp_id]
    have hi := polarizedCliffordLift_annihilator n A z e w hw
    refine ⟨e, ?_⟩
    change (S⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) *
      CliffordAlgebra.ι (spinPolarizationForm n) (0, w) * S = _
    calc
      _ = (S⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) *
        (CliffordAlgebra.ι (spinPolarizationForm n) (0, w) * S) := by rw [mul_assoc]
      _ = (S⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) *
        (S * CliffordAlgebra.ι (spinPolarizationForm n) (0, e)) := by rw [hi]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  · intro w
    obtain ⟨e, he⟩ := spinPolarizationContraction_surjective n
      ((spinPolarizationContraction n w).comp (Matrix.toLin' (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val))
    have hi := polarizedCliffordLift_annihilator n A z w e he
    refine ⟨e, ?_⟩
    change (S : CliffordAlgebra (spinPolarizationForm n)) *
      CliffordAlgebra.ι (spinPolarizationForm n) (0, w) * (S⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) = _
    rw [hi, mul_assoc, Units.mul_inv, mul_one]

/-- The actual original real unitary Spin pullback has exactly one
element for each unitary matrix with a prescribed square root of its determinant. -/
theorem exists_unique_original_unitary_spin_coordinates (n : ℕ) (hn : 0 < n)
    (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1)
    (A : unitarySignatureGroup (Matrix.diagonal d)) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A.val : Matrix (Fin n) (Fin n) ℂ).det) :
    ∃! s : realSpinUnitaryPullback n d,
      realSpinUnitaryProjection n d s = A ∧ realSpinHalfDeterminant n d hd s = z := by
  obtain ⟨s₀, hs₀⟩ := exists_original_real_spin_lift n hn d hd A z hz
  have hsN : s₀ ∈ realSpinUnitaryPullback n d := by
    rw [← realSpinPolarizationNormalizer_eq_unitaryPullback n d hd]
    change realSpinPolarizationUnits n d s₀ ∈ cliffordAnnihilatorNormalizer n
    rw [hs₀]
    exact polarizedCliffordLift_mem_annihilatorNormalizer n A.val z
  let s : realSpinUnitaryPullback n d := ⟨s₀, hsN⟩
  let E := ExteriorAlgebra ℂ (Fin n → ℂ)
  let F := spinPolarizationCliffordAction n
  have hF : F (realSpinPolarizationUnits n d s.val : CliffordAlgebra (spinPolarizationForm n)) =
      F (polarizedCliffordLift n A.val z : CliffordAlgebra (spinPolarizationForm n)) :=
    congrArg (fun u : (CliffordAlgebra (spinPolarizationForm n))ˣ ↦ F u.val) hs₀
  have hω : (realSpinUnitaryVacuumCharacter n d hd s : ℂ) = (z : ℂ)⁻¹ := by
    have h := congrArg (fun T : Module.End ℂ E ↦ T 1) hF
    change spinPolarizationCliffordAction n
      (realSpinPolarizationUnits n d s.val : CliffordAlgebra (spinPolarizationForm n)) 1 =
        spinPolarizationCliffordAction n (polarizedCliffordLift n A.val z : CliffordAlgebra (spinPolarizationForm n)) 1 at h
    simp only [realSpinUnitary_exterior_action n d hd s, map_one,
      polarizedCliffordLift_vacuum] at h
    apply (algebraMap ℂ E).injective
    simpa only [Algebra.algebraMap_eq_smul_one] using h
  have hη : realSpinHalfDeterminant n d hd s = z := by
    apply Units.ext
    change (realSpinUnitaryVacuumCharacter n d hd s : ℂ)⁻¹ = (z : ℂ)
    rw [hω, inv_inv]
  have hV (v : Fin n → ℂ) :
      ((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ).mulVec v =
        (A.val : Matrix (Fin n) (Fin n) ℂ).mulVec v := by
    have h := congrArg (fun T : Module.End ℂ E ↦ T (ExteriorAlgebra.ι ℂ v)) hF
    change spinPolarizationCliffordAction n
      (realSpinPolarizationUnits n d s.val : CliffordAlgebra (spinPolarizationForm n)) (ExteriorAlgebra.ι ℂ v) =
        spinPolarizationCliffordAction n (polarizedCliffordLift n A.val z : CliffordAlgebra (spinPolarizationForm n)) (ExteriorAlgebra.ι ℂ v) at h
    simp only [realSpinUnitary_exterior_action n d hd s, polarizedCliffordLift_action,
      ExteriorAlgebra.map_apply_ι, hω] at h
    have hh := congrArg (fun x : E ↦ (z : ℂ) • x) h
    simp only [smul_smul, mul_inv_cancel₀ (Units.ne_zero z), one_smul] at hh
    exact clifford_ι_injective_over_field (0 : QuadraticForm ℂ (Fin n → ℂ)) hh
  have hA : realSpinUnitaryProjection n d s = A := by
    apply Subtype.ext
    apply Units.ext
    exact Matrix.mulVec_injective (funext hV)
  refine ⟨s, ⟨hA, hη⟩, ?_⟩
  intro t ht
  apply realSpinUnitary_coordinates_injective n d hd
  exact Prod.ext (ht.1.trans hA.symm) (ht.2.trans hη.symm)

/-- The determinant-square-root group over the actual unitary factor. -/
def unitaryDeterminantSquareRootGroup (n : ℕ) (d : Fin n → ℝ) :
    Subgroup (unitarySignatureGroup (Matrix.diagonal d) × ℂˣ) where
  carrier := {p | (p.2 : ℂ) ^ 2 = (p.1.val : Matrix (Fin n) (Fin n) ℂ).det}
  one_mem' := by simp
  mul_mem' := by
    intro p q hp hq
    change ((p.2 : ℂ) * (q.2 : ℂ)) ^ 2 =
      ((p.1.val : Matrix (Fin n) (Fin n) ℂ) * (q.1.val : Matrix (Fin n) (Fin n) ℂ)).det
    rw [mul_pow, Matrix.det_mul, hp, hq]
  inv_mem' := by
    intro p hp
    simp only [Set.mem_setOf_eq, Prod.fst_inv, Prod.snd_inv, Subgroup.coe_inv,
      Units.val_inv_eq_inv_val]
    have hdet : ((p.1.val⁻¹).val : Matrix (Fin n) (Fin n) ℂ).det =
        ((p.1.val : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ := by
      simpa only [Units.coe_map, Units.val_inv_eq_inv_val, Matrix.coe_detMonoidHom] using
        congrArg Units.val (map_inv (Units.map (Matrix.detMonoidHom :
          Matrix (Fin n) (Fin n) ℂ →* ℂ)) p.1.val)
    rw [inv_pow, hp, hdet]

/-- The unitary projection and the constructed half-determinant as a
homomorphism from the original real Spin pullback. -/
def realSpinUnitaryCoverCoordinates (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1) :
    realSpinUnitaryPullback n d →* unitaryDeterminantSquareRootGroup n d where
  toFun s := ⟨(realSpinUnitaryProjection n d s, realSpinHalfDeterminant n d hd s),
    realSpinHalfDeterminant_square n d hd s⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_mul' s t := Subtype.ext (Prod.ext (map_mul _ s t) (map_mul _ s t))

/-- A group isomorphism from the actual original real
unitary Spin pullback to its determinant-square-root group. -/
def originalUnitarySpinCoverEquiv (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) :
    realSpinUnitaryPullback n d ≃* unitaryDeterminantSquareRootGroup n d :=
  MulEquiv.ofBijective (realSpinUnitaryCoverCoordinates n d hd) ⟨by
    intro s t h
    apply realSpinUnitary_coordinates_injective n d hd
    exact congrArg Subtype.val h, by
    rintro ⟨⟨A, z⟩, hz⟩
    obtain ⟨s, hs, _⟩ := exists_unique_original_unitary_spin_coordinates n hn d hd A z hz
    exact ⟨s, Subtype.ext (Prod.ext hs.1 hs.2)⟩⟩

end ClassicalFPP.SectionSix
