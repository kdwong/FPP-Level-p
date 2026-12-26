import ClassicalFPP.SectionFourPlaneDiscreteSeriesWeights

/-! The infinitesimal character of the two-string plane module. -/

noncomputable section

namespace ClassicalFPP.SectionFour.RealPlane

/-- The standard quadratic Casimir in the normalization
`[H,E]=2E`, `[H,F]=-2F`, `[E,F]=H`. -/
def planeDiscreteCasimir (k : ℕ) : Module.End ℂ planeDiscreteCarrier :=
  (planeDiscreteH k).comp (planeDiscreteH k) +
    (2 : ℂ) • planeDiscreteH k +
    (4 : ℂ) • ((planeDiscreteF k).comp (planeDiscreteE k))

theorem planeDiscreteCasimir_basis (k : ℕ) (s : Bool) (n : ℕ) :
    planeDiscreteCasimir k (planeDiscreteBasis s n) =
      ((k : ℂ) * ((k : ℂ) - 2)) • planeDiscreteBasis s n := by
  cases s with
  | false =>
    cases n with
    | zero =>
      simp [planeDiscreteCasimir, LinearMap.add_apply,
        LinearMap.comp_apply, planeDiscreteWeight, smul_smul]
      module
    | succ n =>
      simp [planeDiscreteCasimir, LinearMap.add_apply,
        LinearMap.comp_apply, planeDiscreteWeight, smul_smul]
      module
  | true =>
    simp [planeDiscreteCasimir, LinearMap.add_apply,
      LinearMap.comp_apply, planeDiscreteWeight, smul_smul]
    module

/-- Both discrete-series strings have the same quadratic Casimir
eigenvalue $k(k-2)$. -/
theorem planeDiscreteCasimir_scalar (k : ℕ) :
    planeDiscreteCasimir k =
      ((k : ℂ) * ((k : ℂ) - 2)) •
        (1 : Module.End ℂ planeDiscreteCarrier) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  change planeDiscreteCasimir k (Finsupp.single (s, n) c) =
    (((k : ℂ) * ((k : ℂ) - 2)) •
      (1 : Module.End ℂ planeDiscreteCarrier)) (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul]
  change c • planeDiscreteCasimir k (planeDiscreteBasis s n) =
    (((k : ℂ) * ((k : ℂ) - 2)) •
      (1 : Module.End ℂ planeDiscreteCarrier))
        (c • planeDiscreteBasis s n)
  rw [planeDiscreteCasimir_basis]
  simp [smul_smul]

end ClassicalFPP.SectionFour.RealPlane
