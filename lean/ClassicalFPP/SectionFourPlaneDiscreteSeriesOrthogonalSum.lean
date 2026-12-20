import ClassicalFPP.SectionFourPlaneDiscreteSeriesOrthogonalPair
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Basis.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-! The algebraic sum of the actual orthogonal-plane extreme constituents. -/

noncomputable section

open Matrix Representation Module Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator DirectSum

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

private def planeDiscreteSymmetricPowerAction (j : ℕ) :
    Representation ℂ planeOriginalPlaneCompact
      (Sym[ℂ]^j (Fin 2 → ℂ)) :=
  Classical.choose (exists_planeDiscreteSmoothSymmetricPower j)

private theorem planeDiscreteSymmetricPowerFinite (j : ℕ) :
    Module.Finite ℂ (Sym[ℂ]^j (Fin 2 → ℂ)) :=
  Classical.choose (Classical.choose_spec (exists_planeDiscreteSmoothSymmetricPower j))

private theorem planeDiscreteSymmetricPowerAction_smooth (j : ℕ) :
    @IsSmoothFiniteRepresentation
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ))
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance inferInstance inferInstance
      (planeDiscreteSymmetricPowerFinite j) (planeDiscreteSymmetricPowerAction j) :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_planeDiscreteSmoothSymmetricPower j))).1

private theorem planeDiscreteSymmetricPowerAction_pure (j : ℕ)
    (g : planeOriginalPlaneCompact) (x : Fin j → (Fin 2 → ℂ)) :
    planeDiscreteSymmetricPowerAction j g (SymmetricPower.tprod ℂ x) =
      SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x) :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_planeDiscreteSmoothSymmetricPower j))).2 g x

/-- The actual orthogonal-plane action on the two extreme vectors in degree
`j`. -/
def planeDiscreteExtremeCompactType (j : ℕ) :
    Representation ℂ planeOriginalPlaneCompact (planeDiscreteExtremeSpan j) :=
  (planeDiscreteExtremeSubrepresentation j
    (planeDiscreteSymmetricPowerAction j)
    (planeDiscreteSymmetricPowerAction_pure j)).toRepresentation

private theorem planeDiscreteExtremeCompactFinite (j : ℕ) :
    Module.Finite ℂ (planeDiscreteExtremeSpan j) := by
  letI : Module.Finite ℂ (Sym[ℂ]^j (Fin 2 → ℂ)) :=
    planeDiscreteSymmetricPowerFinite j
  exact Module.Finite.of_injective
    (planeDiscreteExtremeSpan j).subtype Subtype.val_injective

/-- Each extreme orthogonal constituent is smooth and finite dimensional. -/
theorem planeDiscreteExtremeCompactType_smooth (j : ℕ) :
    @IsSmoothFiniteRepresentation
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact (planeDiscreteExtremeSpan j)
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance inferInstance inferInstance
      (planeDiscreteExtremeCompactFinite j) (planeDiscreteExtremeCompactType j) := by
  let N := planeDiscreteExtremeSubrepresentation j
    (planeDiscreteSymmetricPowerAction j)
    (planeDiscreteSymmetricPowerAction_pure j)
  let e : N.toRepresentation.IntertwiningMap (planeDiscreteSymmetricPowerAction j) :=
    ⟨N.toSubmodule.subtype, fun _ => by ext; rfl⟩
  letI : ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
    planeOriginalPlaneCompactChart
  exact isSmoothFiniteRepresentation_of_injective_intertwiner e
    Subtype.val_injective (planeDiscreteExtremeCompactFinite j)
    (planeDiscreteSymmetricPowerFinite j)
    (planeDiscreteSymmetricPowerAction_smooth j)

/-- The algebraic sum of the extreme orthogonal constituents in degrees
`k + 2n`, for nonnegative `n`. -/
abbrev planeDiscreteCompactCarrier (k : ℕ) :=
  ⨁ n : ℕ, ↥(planeDiscreteExtremeSpan (k + 2 * n))

/-- The actual orthogonal-plane action on the algebraic sum of extreme
constituents. -/
def planeDiscreteCompactSum (k : ℕ) :
    Representation ℂ planeOriginalPlaneCompact (planeDiscreteCompactCarrier k) :=
  Representation.directSum (fun n : ℕ => planeDiscreteExtremeCompactType (k + 2 * n))

/-- The two pure symmetric tensors form a distinguished basis of the extreme
constituent in every positive degree. -/
def planeDiscreteExtremeBasis (j : ℕ) (hj : 0 < j) :
    Basis (Fin 2) ℂ (planeDiscreteExtremeSpan j) :=
  Module.Basis.span (planeDiscreteExtremeTensor_linearIndependent j hj)

/-- Coordinates of the extreme constituent with respect to its two pure
tensors. -/
def planeDiscreteExtremeCoordinates (j : ℕ) (hj : 0 < j) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] (planeDiscreteExtremeSpan j) :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 2)).symm.trans
    (planeDiscreteExtremeBasis j hj).repr.symm

theorem planeDiscreteExtremeCoordinates_single (j : ℕ) (hj : 0 < j)
    (i : Fin 2) :
    planeDiscreteExtremeCoordinates j hj (Pi.single i (1 : ℂ)) =
      planeDiscreteExtremeBasis j hj i := by
  simp [planeDiscreteExtremeCoordinates]

theorem planeDiscreteExtremeCoordinates_positive (j : ℕ) (hj : 0 < j) :
    ((planeDiscreteExtremeCoordinates j hj) (Pi.single 0 (1 : ℂ))).val =
      planeDiscretePositiveTensor j := by
  rw [planeDiscreteExtremeCoordinates_single]
  exact Module.Basis.coe_span_apply (planeDiscreteExtremeTensor_linearIndependent j hj) 0

theorem planeDiscreteExtremeCoordinates_negative (j : ℕ) (hj : 0 < j) :
    ((planeDiscreteExtremeCoordinates j hj) (Pi.single 1 (1 : ℂ))).val =
      planeDiscreteNegativeTensor j := by
  rw [planeDiscreteExtremeCoordinates_single]
  exact Module.Basis.coe_span_apply (planeDiscreteExtremeTensor_linearIndependent j hj) 1

/-- The two-string algebraic module is linearly equivalent to the direct sum
of extreme orthogonal constituents. -/
def planeDiscreteCarrierEquiv (k : ℕ) (hk : 0 < k) :
    planeDiscreteCarrier ≃ₗ[ℂ] planeDiscreteCompactCarrier k := by
  let e₁ : planeDiscreteCarrier ≃ₗ[ℂ] ((ℕ × Bool) →₀ ℂ) :=
    Finsupp.domLCongr (Equiv.prodComm Bool ℕ)
  let e₂ : ((ℕ × Bool) →₀ ℂ) ≃ₗ[ℂ] (ℕ →₀ (Bool →₀ ℂ)) :=
    Finsupp.curryLinearEquiv ℂ
  let e₃ : (Bool →₀ ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    (Finsupp.linearEquivFunOnFinite ℂ ℂ Bool).trans
      (LinearEquiv.funCongrLeft ℂ ℂ (finTwoEquiv.trans Equiv.boolNot))
  let e₄ : (ℕ →₀ (Bool →₀ ℂ)) ≃ₗ[ℂ] (ℕ →₀ (Fin 2 → ℂ)) :=
    Finsupp.mapRange.linearEquiv e₃
  let e₅ : (ℕ →₀ (Fin 2 → ℂ)) ≃ₗ[ℂ] (⨁ _ : ℕ, Fin 2 → ℂ) :=
    finsuppLEquivDirectSum ℂ (Fin 2 → ℂ) ℕ
  let e₆ : (⨁ _ : ℕ, Fin 2 → ℂ) ≃ₗ[ℂ] planeDiscreteCompactCarrier k :=
    DFinsupp.mapRange.linearEquiv (fun n : ℕ =>
      planeDiscreteExtremeCoordinates (k + 2 * n) (by omega))
  exact e₁.trans (e₂.trans (e₄.trans (e₅.trans e₆)))

/-- The actual orthogonal-plane action on the original algebraic two-string
space, transported from the sum of its compact constituents. -/
def planeDiscreteCompactAction (k : ℕ) (hk : 0 < k) :
    Representation ℂ planeOriginalPlaneCompact planeDiscreteCarrier :=
  (((planeDiscreteCarrierEquiv k hk).symm.conjAlgEquiv ℂ).toAlgHom.toMonoidHom).comp
    (planeDiscreteCompactSum k)

theorem planeDiscreteExtremeCompactType_reflection_positive (j : ℕ) :
    planeDiscreteExtremeCompactType j planeOriginalPlaneReflection
      ⟨planeDiscretePositiveTensor j,
        planeDiscretePositiveTensor_mem_extremeSpan j⟩ =
      ⟨planeDiscreteNegativeTensor j,
        planeDiscreteNegativeTensor_mem_extremeSpan j⟩ := by
  apply Subtype.ext
  change planeDiscreteSymmetricPowerAction j planeOriginalPlaneReflection
    (planeDiscretePositiveTensor j) = planeDiscreteNegativeTensor j
  rw [planeDiscretePositiveTensor, planeDiscreteSymmetricPowerAction_pure]
  simp [planeDiscreteNegativeTensor, Function.comp_def,
    planeDiscreteDefining_reflection_positive]

theorem planeDiscreteExtremeCompactType_reflection_negative (j : ℕ) :
    planeDiscreteExtremeCompactType j planeOriginalPlaneReflection
      ⟨planeDiscreteNegativeTensor j,
        planeDiscreteNegativeTensor_mem_extremeSpan j⟩ =
      ⟨planeDiscretePositiveTensor j,
        planeDiscretePositiveTensor_mem_extremeSpan j⟩ := by
  apply Subtype.ext
  change planeDiscreteSymmetricPowerAction j planeOriginalPlaneReflection
    (planeDiscreteNegativeTensor j) = planeDiscretePositiveTensor j
  rw [planeDiscreteNegativeTensor, planeDiscreteSymmetricPowerAction_pure]
  simp [planeDiscretePositiveTensor, Function.comp_def,
    planeDiscreteDefining_reflection_negative]

theorem planeDiscreteExtremeCompactType_positive_circle (j : ℕ) (t : ℝ) :
    planeDiscreteExtremeCompactType j (planeDiscreteCircleRotation t)
      ⟨planeDiscretePositiveTensor j,
        planeDiscretePositiveTensor_mem_extremeSpan j⟩ =
      (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j) •
        ⟨planeDiscretePositiveTensor j,
          planeDiscretePositiveTensor_mem_extremeSpan j⟩ := by
  apply Subtype.ext
  change planeDiscreteSymmetricPowerAction j (planeDiscreteCircleRotation t)
      (planeDiscretePositiveTensor j) =
        (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j) •
          planeDiscretePositiveTensor j
  exact planeDiscretePositiveTensor_circle j _
    (planeDiscreteSymmetricPowerAction_pure j) t

theorem planeDiscreteExtremeCompactType_negative_circle (j : ℕ) (t : ℝ) :
    planeDiscreteExtremeCompactType j (planeDiscreteCircleRotation t)
      ⟨planeDiscreteNegativeTensor j,
        planeDiscreteNegativeTensor_mem_extremeSpan j⟩ =
      (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ j) •
        ⟨planeDiscreteNegativeTensor j,
          planeDiscreteNegativeTensor_mem_extremeSpan j⟩ := by
  apply Subtype.ext
  change planeDiscreteSymmetricPowerAction j (planeDiscreteCircleRotation t)
      (planeDiscreteNegativeTensor j) =
        (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ j) •
          planeDiscreteNegativeTensor j
  exact planeDiscreteNegativeTensor_circle j _
    (planeDiscreteSymmetricPowerAction_pure j) t

theorem planeDiscreteCarrierEquiv_positive (k : ℕ) (hk : 0 < k) (n : ℕ) :
    planeDiscreteCarrierEquiv k hk (planeDiscreteBasis true n) =
      DirectSum.lof ℂ ℕ (fun m => planeDiscreteExtremeSpan (k + 2 * m)) n
        ⟨planeDiscretePositiveTensor (k + 2 * n),
          planeDiscretePositiveTensor_mem_extremeSpan _⟩ := by
  simp [planeDiscreteCarrierEquiv, planeDiscreteBasis]
  change DirectSum.lmap
      (fun m : ℕ =>
        (planeDiscreteExtremeCoordinates (k + 2 * m) (by omega)).toLinearMap)
      (DirectSum.lof ℂ ℕ (fun _ => Fin 2 → ℂ) n
        ((LinearMap.funLeft ℂ ℂ (fun i : Fin 2 => finTwoEquiv i))
          ((LinearMap.funLeft ℂ ℂ (fun b : Bool => Equiv.boolNot b))
            (Pi.single true (1 : ℂ))))) = _
  rw [DirectSum.lmap_lof]
  congr 1
  apply Subtype.ext
  have hfun :
      (LinearMap.funLeft ℂ ℂ (fun i : Fin 2 => finTwoEquiv i))
          ((LinearMap.funLeft ℂ ℂ (fun b : Bool => Equiv.boolNot b))
            (Pi.single true (1 : ℂ))) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [finTwoEquiv, Equiv.boolNot]
  rw [hfun]
  exact planeDiscreteExtremeCoordinates_positive (k + 2 * n) (by omega)

theorem planeDiscreteCarrierEquiv_negative (k : ℕ) (hk : 0 < k) (n : ℕ) :
    planeDiscreteCarrierEquiv k hk (planeDiscreteBasis false n) =
      DirectSum.lof ℂ ℕ (fun m => planeDiscreteExtremeSpan (k + 2 * m)) n
        ⟨planeDiscreteNegativeTensor (k + 2 * n),
          planeDiscreteNegativeTensor_mem_extremeSpan _⟩ := by
  simp [planeDiscreteCarrierEquiv, planeDiscreteBasis]
  change DirectSum.lmap
      (fun m : ℕ =>
        (planeDiscreteExtremeCoordinates (k + 2 * m) (by omega)).toLinearMap)
      (DirectSum.lof ℂ ℕ (fun _ => Fin 2 → ℂ) n
        ((LinearMap.funLeft ℂ ℂ (fun i : Fin 2 => finTwoEquiv i))
          ((LinearMap.funLeft ℂ ℂ (fun b : Bool => Equiv.boolNot b))
            (Pi.single false (1 : ℂ))))) = _
  rw [DirectSum.lmap_lof]
  congr 1
  apply Subtype.ext
  have hfun :
      (LinearMap.funLeft ℂ ℂ (fun i : Fin 2 => finTwoEquiv i))
          ((LinearMap.funLeft ℂ ℂ (fun b : Bool => Equiv.boolNot b))
            (Pi.single false (1 : ℂ))) = Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [finTwoEquiv, Equiv.boolNot]
  rw [hfun]
  exact planeDiscreteExtremeCoordinates_negative (k + 2 * n) (by omega)

/-- Reflection exchanges the two basis vectors at every level of the
two-string module. -/
theorem planeDiscreteCompactAction_reflection_positive
    (k : ℕ) (hk : 0 < k) (n : ℕ) :
    planeDiscreteCompactAction k hk planeOriginalPlaneReflection
      (planeDiscreteBasis true n) = planeDiscreteBasis false n := by
  apply (planeDiscreteCarrierEquiv k hk).injective
  simp [planeDiscreteCompactAction, LinearEquiv.conjAlgEquiv_apply,
    planeDiscreteCompactSum, planeDiscreteCarrierEquiv_positive,
    planeDiscreteCarrierEquiv_negative,
    planeDiscreteExtremeCompactType_reflection_positive]

theorem planeDiscreteCompactAction_reflection_negative
    (k : ℕ) (hk : 0 < k) (n : ℕ) :
    planeDiscreteCompactAction k hk planeOriginalPlaneReflection
      (planeDiscreteBasis false n) = planeDiscreteBasis true n := by
  apply (planeDiscreteCarrierEquiv k hk).injective
  simp [planeDiscreteCompactAction, LinearEquiv.conjAlgEquiv_apply,
    planeDiscreteCompactSum, planeDiscreteCarrierEquiv_positive,
    planeDiscreteCarrierEquiv_negative,
    planeDiscreteExtremeCompactType_reflection_negative]

/-- The compact coordinate reflection acts by the same endomorphism as the
algebraically defined exchange of the two weight strings. -/
theorem planeDiscreteCompactAction_reflection_eq
    (k : ℕ) (hk : 0 < k) :
    planeDiscreteCompactAction k hk planeOriginalPlaneReflection =
      planeDiscreteReflection := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  change (planeDiscreteCompactAction k hk planeOriginalPlaneReflection)
      (Finsupp.single (s, n) c) =
        planeDiscreteReflection (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  cases s with
  | false =>
      exact (planeDiscreteCompactAction_reflection_negative k hk n).trans
        (planeDiscreteReflection_basis false n).symm
  | true =>
      exact (planeDiscreteCompactAction_reflection_positive k hk n).trans
        (planeDiscreteReflection_basis true n).symm

/-- On the generating plane Lie algebra triple, the actual compact
reflection has the required covariance with the two-string Lie action. -/
theorem planeDiscreteCompactAction_reflection_covariant
    (k : ℕ) (hk : 0 < k) :
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteH k) =
      -(planeDiscreteH k).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) ∧
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteE k) =
      (planeDiscreteF k).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) ∧
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteF k) =
      (planeDiscreteE k).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) := by
  rw [planeDiscreteCompactAction_reflection_eq k hk]
  exact ⟨planeDiscreteReflection_H k,
    planeDiscreteReflection_E k, planeDiscreteReflection_F k⟩

/-- The positive string has circle weights `k + 2n` under the actual
orthogonal-plane compact action. -/
theorem planeDiscreteCompactAction_positive_circle
    (k : ℕ) (hk : 0 < k) (n : ℕ) (t : ℝ) :
    planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)
      (planeDiscreteBasis true n) =
      (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ (k + 2 * n)) •
        planeDiscreteBasis true n := by
  apply (planeDiscreteCarrierEquiv k hk).injective
  simp [planeDiscreteCompactAction, LinearEquiv.conjAlgEquiv_apply,
    planeDiscreteCompactSum, planeDiscreteCarrierEquiv_positive,
    planeDiscreteExtremeCompactType_positive_circle]
  rw [← map_smul]
  congr 1

/-- The negative string has circle weights `-k - 2n` under the actual
orthogonal-plane compact action. -/
theorem planeDiscreteCompactAction_negative_circle
    (k : ℕ) (hk : 0 < k) (n : ℕ) (t : ℝ) :
    planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)
      (planeDiscreteBasis false n) =
      (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ (k + 2 * n)) •
        planeDiscreteBasis false n := by
  apply (planeDiscreteCarrierEquiv k hk).injective
  simp [planeDiscreteCompactAction, LinearEquiv.conjAlgEquiv_apply,
    planeDiscreteCompactSum, planeDiscreteCarrierEquiv_negative,
    planeDiscreteExtremeCompactType_negative_circle]
  rw [← map_smul]
  congr 1

/-- Distinct basis vectors of the two-string module have distinct Cartan
weights when the lowest weight is positive. -/
theorem planeDiscreteWeight_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun i : Bool × ℕ => planeDiscreteWeight k i.1 i.2) := by
  rintro ⟨s, n⟩ ⟨t, m⟩ he
  cases s with
  | false =>
      cases t with
      | false =>
          have hc : (k : ℂ) + 2 * (n : ℂ) =
              (k : ℂ) + 2 * (m : ℂ) := by
            have h := (show -((k : ℂ) + 2 * (n : ℂ)) =
              -((k : ℂ) + 2 * (m : ℂ)) by
                simpa [planeDiscreteWeight] using he)
            exact neg_injective h
          have hh : (k : ℤ) + 2 * (n : ℤ) =
              (k : ℤ) + 2 * (m : ℤ) := by
            exact_mod_cast hc
          congr 1
          omega
      | true =>
          have hc : -((k : ℂ) + 2 * (n : ℂ)) =
              (k : ℂ) + 2 * (m : ℂ) := by
            simpa [planeDiscreteWeight] using he
          have hh : -((k : ℤ) + 2 * (n : ℤ)) =
              (k : ℤ) + 2 * (m : ℤ) := by
            exact_mod_cast hc
          omega
  | true =>
      cases t with
      | false =>
          have hc : (k : ℂ) + 2 * (n : ℂ) =
              -((k : ℂ) + 2 * (m : ℂ)) := by
            simpa [planeDiscreteWeight] using he
          have hh : (k : ℤ) + 2 * (n : ℤ) =
              -((k : ℤ) + 2 * (m : ℤ)) := by
            exact_mod_cast hc
          omega
      | true =>
          have hc : (k : ℂ) + 2 * (n : ℂ) =
              (k : ℂ) + 2 * (m : ℂ) := by
            simpa [planeDiscreteWeight] using he
          have hh : (k : ℤ) + 2 * (n : ℤ) =
              (k : ℤ) + 2 * (m : ℤ) := by
            exact_mod_cast hc
          congr 1
          omega

/-- Every Cartan eigenvector of a prescribed weight is a scalar multiple of
the corresponding basis vector. -/
theorem planeDiscreteH_eigenvector (k : ℕ) (hk : 0 < k)
    (i : Bool × ℕ) (v : planeDiscreteCarrier)
    (hv : planeDiscreteH k v = planeDiscreteWeight k i.1 i.2 • v) :
    v = v i • planeDiscreteBasis i.1 i.2 := by
  apply Finsupp.ext
  intro j
  by_cases hji : j = i
  · subst j
    simp [planeDiscreteBasis]
  · have he := congrArg (fun w : planeDiscreteCarrier => w j) hv
    rw [planeDiscreteH_apply] at he
    change planeDiscreteWeight k j.1 j.2 * v j =
      planeDiscreteWeight k i.1 i.2 * v j at he
    have hne : planeDiscreteWeight k j.1 j.2 ≠
        planeDiscreteWeight k i.1 i.2 := by
      intro h
      exact hji ((planeDiscreteWeight_injective k hk) h)
    have hz : v j = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
      calc
        (planeDiscreteWeight k j.1 j.2 - planeDiscreteWeight k i.1 i.2) * v j =
            planeDiscreteWeight k j.1 j.2 * v j -
              planeDiscreteWeight k i.1 i.2 * v j := by ring
        _ = 0 := sub_eq_zero.mpr he
    simp [planeDiscreteBasis, hji, hz]

/-- A nonzero subspace invariant under the Cartan operator contains one
standard weight vector. -/
theorem planeDiscreteInvariant_contains_basis (k : ℕ) (hk : 0 < k)
    (W : Submodule ℂ planeDiscreteCarrier)
    (hH : ∀ v ∈ W, planeDiscreteH k v ∈ W)
    (hne : ∃ v : planeDiscreteCarrier, v ∈ W ∧ v ≠ 0) :
    ∃ i : Bool × ℕ, planeDiscreteBasis i.1 i.2 ∈ W := by
  classical
  let P : ℕ → Prop := fun d =>
    ∃ v : planeDiscreteCarrier, v ∈ W ∧ v ≠ 0 ∧ v.support.card = d
  have hP : ∃ d, P d := by
    obtain ⟨v, hvW, hv0⟩ := hne
    exact ⟨v.support.card, v, hvW, hv0, rfl⟩
  obtain ⟨v, hvW, hv0, hcard⟩ := Nat.find_spec hP
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv0
  let u : planeDiscreteCarrier :=
    planeDiscreteH k v - planeDiscreteWeight k i.1 i.2 • v
  have huW : u ∈ W := W.sub_mem (hH v hvW) (W.smul_mem _ hvW)
  have hui : u i = 0 := by
    change (planeDiscreteH k v) i - planeDiscreteWeight k i.1 i.2 * v i = 0
    rw [planeDiscreteH_apply]
    simp
  have hsub : u.support ⊆ v.support := by
    intro j hj
    by_contra hn
    have hvj : v j = 0 := by
      simpa only [Finsupp.mem_support_iff, not_not] using hn
    have huj : u j = 0 := by
      change (planeDiscreteH k v) j - planeDiscreteWeight k i.1 i.2 * v j = 0
      rw [planeDiscreteH_apply]
      simp [hvj]
    exact (Finsupp.mem_support_iff.mp hj) huj
  have hstrict : u.support ⊂ v.support := by
    apply (Finset.ssubset_iff_subset_ne).2
    refine ⟨hsub, ?_⟩
    intro he
    have hiu : i ∈ u.support := he.symm ▸ hi
    exact (Finsupp.mem_support_iff.mp hiu) hui
  have hlt : u.support.card < v.support.card := Finset.card_lt_card hstrict
  by_cases hu0 : u = 0
  · have heig : planeDiscreteH k v =
        planeDiscreteWeight k i.1 i.2 • v := sub_eq_zero.mp hu0
    have hvrep := planeDiscreteH_eigenvector k hk i v heig
    have hcoeff : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
    refine ⟨i, ?_⟩
    have hscale : (v i)⁻¹ • v ∈ W := W.smul_mem _ hvW
    have heq : planeDiscreteBasis i.1 i.2 = (v i)⁻¹ • v := by
      calc
        planeDiscreteBasis i.1 i.2 =
            (v i)⁻¹ • (v i • planeDiscreteBasis i.1 i.2) := by
              rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
        _ = (v i)⁻¹ • v :=
          congrArg (fun w : planeDiscreteCarrier => (v i)⁻¹ • w) hvrep.symm
    rw [heq]
    exact hscale
  · have hle : Nat.find hP ≤ u.support.card :=
      Nat.find_min' hP ⟨u, huW, hu0, rfl⟩
    omega

private theorem planeDiscreteLadderCoeff_ne_zero (k : ℕ) (hk : 0 < k)
    (n : ℕ) : -((n + 1 : ℂ) * ((k : ℂ) + n)) ≠ 0 := by
  have h₁ : (n + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : n + 1 ≠ 0)
  have h₂ : (k : ℂ) + (n : ℂ) ≠ 0 := by
    have hkn : k + n ≠ 0 := by omega
    exact_mod_cast hkn
  exact neg_ne_zero.mpr (mul_ne_zero h₁ h₂)

private theorem planeDiscretePositiveLowest_mem (k : ℕ) (hk : 0 < k)
    (W : Submodule ℂ planeDiscreteCarrier)
    (hF : ∀ v ∈ W, planeDiscreteF k v ∈ W)
    (n : ℕ) (hn : planeDiscreteBasis true n ∈ W) :
    planeDiscreteBasis true 0 ∈ W := by
  induction n with
  | zero => exact hn
  | succ n ih =>
      have h := hF _ hn
      rw [planeDiscreteF_positive_succ] at h
      let c : ℂ := -((n + 1 : ℂ) * ((k : ℂ) + n))
      have hc : c ≠ 0 := planeDiscreteLadderCoeff_ne_zero k hk n
      have hs : c⁻¹ • (c • planeDiscreteBasis true n) ∈ W :=
        W.smul_mem _ h
      have hm : planeDiscreteBasis true n ∈ W := by
        simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hs
      exact ih hm

private theorem planeDiscreteNegativeLowest_mem (k : ℕ) (hk : 0 < k)
    (W : Submodule ℂ planeDiscreteCarrier)
    (hE : ∀ v ∈ W, planeDiscreteE k v ∈ W)
    (n : ℕ) (hn : planeDiscreteBasis false n ∈ W) :
    planeDiscreteBasis false 0 ∈ W := by
  induction n with
  | zero => exact hn
  | succ n ih =>
      have h := hE _ hn
      rw [planeDiscreteE_negative_succ] at h
      let c : ℂ := -((n + 1 : ℂ) * ((k : ℂ) + n))
      have hc : c ≠ 0 := planeDiscreteLadderCoeff_ne_zero k hk n
      have hs : c⁻¹ • (c • planeDiscreteBasis false n) ∈ W :=
        W.smul_mem _ h
      have hm : planeDiscreteBasis false n ∈ W := by
        simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hs
      exact ih hm

/-- The Cartan, raising, lowering, and compact-reflection operators act
jointly irreducibly on the algebraic two-string space. -/
theorem planeDiscreteJointIrreducible (k : ℕ) (hk : 0 < k)
    (W : Submodule ℂ planeDiscreteCarrier)
    (hH : ∀ v ∈ W, planeDiscreteH k v ∈ W)
    (hE : ∀ v ∈ W, planeDiscreteE k v ∈ W)
    (hF : ∀ v ∈ W, planeDiscreteF k v ∈ W)
    (hR : ∀ v ∈ W, planeDiscreteReflection v ∈ W)
    (hne : ∃ v : planeDiscreteCarrier, v ∈ W ∧ v ≠ 0) :
    W = ⊤ := by
  obtain ⟨⟨s, n⟩, hb⟩ := planeDiscreteInvariant_contains_basis k hk W hH hne
  have hpos : planeDiscreteBasis true 0 ∈ W := by
    cases s with
    | false =>
        have hneg := planeDiscreteNegativeLowest_mem k hk W hE n hb
        simpa using hR _ hneg
    | true => exact planeDiscretePositiveLowest_mem k hk W hF n hb
  have hneg : planeDiscreteBasis false 0 ∈ W := by
    simpa using hR _ hpos
  have hposall : ∀ n : ℕ, planeDiscreteBasis true n ∈ W := by
    intro m
    induction m with
    | zero => exact hpos
    | succ m ih => simpa using hE _ ih
  have hnegall : ∀ n : ℕ, planeDiscreteBasis false n ∈ W := by
    intro m
    induction m with
    | zero => exact hneg
    | succ m ih => simpa using hF _ ih
  apply (Submodule.eq_top_iff').2
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact W.zero_mem
  | add f g hf hg => exact W.add_mem hf hg
  | single i c =>
      rcases i with ⟨s, n⟩
      change Finsupp.single (s, n) c ∈ W
      rw [← Finsupp.smul_single_one]
      cases s with
      | false => exact W.smul_mem _ (hnegall n)
      | true => exact W.smul_mem _ (hposall n)

end ClassicalFPP.SectionFour.RealPlane
