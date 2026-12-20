import ClassicalFPP.SectionFourPlaneDiscreteSeriesWeights

/-! The nonzero lowest-weight coefficient functional on the constructed
real plane discrete series, for use in normalized Frobenius reciprocity. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The coefficient of the positive lowest circle-weight vector. -/
def planeDiscreteLowestFunctional : planeDiscreteCarrier →ₗ[ℂ] ℂ :=
  Finsupp.lapply (true, 0)

theorem planeDiscreteLowestFunctional_nonzero : planeDiscreteLowestFunctional ≠ 0 := by
  intro h
  have he := LinearMap.congr_fun h (planeDiscreteBasis true 0)
  simpa [planeDiscreteLowestFunctional, planeDiscreteBasis] using he

/-- The functional has the inducing Cartan weight k. -/
theorem planeDiscreteLowestFunctional_H (k : ℕ) :
    planeDiscreteLowestFunctional.comp (planeDiscreteH k) =
      (k : ℂ) • planeDiscreteLowestFunctional := by
  apply LinearMap.ext
  intro v
  change (planeDiscreteH k v) (true, 0) = (k : ℂ) * v (true, 0)
  rw [planeDiscreteH_apply]
  simp [planeDiscreteWeight]

/-- The positive nilradical annihilates the coefficient functional. -/
theorem planeDiscreteLowestFunctional_E (k : ℕ) :
    planeDiscreteLowestFunctional.comp (planeDiscreteE k) = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  change planeDiscreteLowestFunctional (planeDiscreteE k (planeDiscreteBasis s n)) = 0
  cases s <;> cases n <;>
    simp only [planeDiscreteE_negative_zero, planeDiscreteE_negative_succ,
      planeDiscreteE_positive, map_smul, map_zero] <;>
    simp [planeDiscreteLowestFunctional, planeDiscreteBasis]

end ClassicalFPP.SectionFour.RealPlane
