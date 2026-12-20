import ClassicalFPP.SectionFiveQuaternionicConstant

/-! The complex defining representation on conjugate-coordinate coefficients. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "W" => PiLp 2 (fun _ : Fin d ↦ ℍ)
local notation "S" => sphere (0 : E) 1
local notation "H" => Lp ℍ 2 (endSphereMeasure E)
local notation "K" => endQuaternionUnitaryGroup d × unitary ℍ

@[simp] theorem endQuaternionTuple_symm_apply (w : W) (i : Fin d) :
    endQuaternion (endQuaternionTuple.symm w) i = w i := by
  rw [← endQuaternionTuple_apply, LinearIsometryEquiv.apply_symm_apply]

theorem endQuaternionTuple_scalarRight (z : ℂ) (v : E) :
    endQuaternionTuple (endQuaternionScalarRight (Quaternion.coeComplex z) v) =
      z • endQuaternionTuple v := by
  apply PiLp.ext
  intro i
  simp [endQuaternionComplex_smul]

theorem endQuaternionTuple_symm_smul (z : ℂ) (w : W) :
    endQuaternionTuple.symm (z • w) =
      endQuaternionScalarRight (Quaternion.coeComplex z) (endQuaternionTuple.symm w) := by
  apply endQuaternionTuple.injective
  simp only [LinearIsometryEquiv.apply_symm_apply, endQuaternionTuple_scalarRight]

def endQuaternionComplexDefiningAction (g : K) : W →ₗ[ℂ] W where
  toFun w := endQuaternionTuple (g.1.val (endQuaternionTuple.symm w))
  map_add' v w := by simp
  map_smul' z w := by
    change endQuaternionTuple (g.1.val (endQuaternionTuple.symm (z • w))) = _
    rw [endQuaternionTuple_symm_smul]
    have h := g.1.property (Quaternion.coeComplex z) (endQuaternionTuple.symm w)
    change g.1.val _ = endQuaternionScalarRight _ _ at h
    rw [h, endQuaternionTuple_scalarRight]
    rfl

def endQuaternionComplexDefiningRepresentation : Representation ℂ K W where
  toFun := endQuaternionComplexDefiningAction
  map_one' := by
    apply LinearMap.ext
    intro w
    exact endQuaternionTuple.apply_symm_apply w
  map_mul' g h := by
    apply LinearMap.ext
    intro w
    change endQuaternionTuple (g.1.val (h.1.val (endQuaternionTuple.symm w))) =
      endQuaternionTuple (g.1.val (endQuaternionTuple.symm
        (endQuaternionTuple (h.1.val (endQuaternionTuple.symm w)))))
    rw [LinearIsometryEquiv.symm_apply_apply]

def endQuaternionComplexDefiningIsometry (g : K) : W →ₗᵢ[ℂ] W where
  toLinearMap := endQuaternionComplexDefiningAction g
  norm_map' w := by
    change ‖endQuaternionTuple (g.1.val (endQuaternionTuple.symm w))‖ = ‖w‖
    simp

variable [NeZero d]

def endQuaternionComplexCoefficient : W →ₗ[ℂ] C(S, ℍ) where
  toFun w := ∑ i, star (endQuaternionContinuous i) * ContinuousMap.const S (w i)
  map_add' v w := by
    apply ContinuousMap.ext
    intro z
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    apply ContinuousMap.ext
    intro z
    simp [mul_assoc, Finset.smul_sum]

omit [NeZero d] in
theorem endQuaternionComplexCoefficient_real (w : W) :
    endQuaternionComplexCoefficient w = endQuaternionRealCoefficient (endQuaternionTuple.symm w) := by
  simp only [endQuaternionComplexCoefficient, endQuaternionRealCoefficient,
    endQuaternionTuple_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]

def endQuaternionComplexInsertion : W →ₗ[ℂ] H :=
  (ContinuousMap.toLp 2 (endSphereMeasure E) ℂ).toLinearMap.comp endQuaternionComplexCoefficient

theorem endQuaternionComplexInsertion_real (w : W) :
    endQuaternionComplexInsertion w =
      (endQuaternionTypeEuclideanEquiv (endQuaternionTuple.symm w) : H) := by
  change endQuaternionLp (endQuaternionComplexCoefficient w) = _
  rw [endQuaternionComplexCoefficient_real, endQuaternionTypeEuclideanEquiv_coe]

theorem endQuaternionComplexInsertion_injective :
    Function.Injective (endQuaternionComplexInsertion (d := d)) := by
  intro v w h
  simp only [endQuaternionComplexInsertion_real] at h
  exact endQuaternionTuple.symm.injective
    (endQuaternionTypeEuclideanEquiv.injective (Subtype.ext h))

theorem endQuaternionComplexInsertion_covariant (g : K) (w : W) :
    endQuaternionComplexProductRepresentation g (endQuaternionComplexInsertion w) =
      endQuaternionComplexInsertion (endQuaternionComplexDefiningRepresentation g w) := by
  simp only [endQuaternionComplexInsertion_real, endQuaternionTypeEuclideanEquiv_coe]
  change endQuaternionProductRepresentation g
    (endQuaternionLp (endQuaternionRealCoefficient (endQuaternionTuple.symm w))) = _
  rw [endQuaternionProductRepresentation_coefficient]
  change endQuaternionLp (endQuaternionRealCoefficient (g.1.val (endQuaternionTuple.symm w))) =
    endQuaternionLp (endQuaternionRealCoefficient (endQuaternionTuple.symm
      (endQuaternionTuple (g.1.val (endQuaternionTuple.symm w)))))
  rw [LinearIsometryEquiv.symm_apply_apply]

def endQuaternionComplexType : Subrepresentation
    (endQuaternionComplexProductRepresentation (d := d)) where
  toSubmodule := endQuaternionComplexInsertion.range
  apply_mem_toSubmodule g {f} hf := by
    obtain ⟨w, rfl⟩ := hf
    exact ⟨endQuaternionComplexDefiningRepresentation g w,
      (endQuaternionComplexInsertion_covariant g w).symm⟩

instance endQuaternionComplexType_finite :
    Module.Finite ℂ (endQuaternionComplexType (d := d)).toSubmodule := Module.Finite.range _

def endQuaternionComplexTypeEquiv : (endQuaternionComplexDefiningRepresentation (d := d)).Equiv
    (endQuaternionComplexType (d := d)).toRepresentation where
  toLinearEquiv := LinearEquiv.ofInjective _ endQuaternionComplexInsertion_injective
  isIntertwining' g := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact (endQuaternionComplexInsertion_covariant g w).symm

theorem endQuaternionComplexType_restrict :
    (endQuaternionComplexType (d := d)).toSubmodule.restrictScalars ℝ = endQuaternionType d := by
  ext f
  constructor
  · rintro ⟨w, rfl⟩
    rw [endQuaternionComplexInsertion_real]
    exact (endQuaternionTypeEuclideanEquiv (endQuaternionTuple.symm w)).property
  · intro hf
    obtain ⟨v, hv⟩ := endQuaternionTypeEuclideanEquiv.surjective ⟨f, hf⟩
    refine ⟨endQuaternionTuple v, ?_⟩
    rw [endQuaternionComplexInsertion_real, LinearIsometryEquiv.symm_apply_apply, hv]

theorem endQuaternionComplexType_finrank :
    Module.finrank ℂ (endQuaternionComplexType (d := d)).toSubmodule = 2 * d := by
  rw [← (endQuaternionComplexTypeEquiv (d := d)).toLinearEquiv.finrank_eq,
    (WithLp.linearEquiv 2 ℂ (Fin d → ℍ)).finrank_eq]
  simp [Module.finrank_pi_fintype, endQuaternionComplex_finrank, Nat.mul_comm]

end ClassicalFPP.SectionFive
