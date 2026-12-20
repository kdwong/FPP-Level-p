import ClassicalFPP.SectionFourPlaneDiscreteSeriesPositiveForm
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactGeneration
import Mathlib.Analysis.InnerProductSpace.Defs

/-! The positive form on the algebraic plane module is Hermitian. -/

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

theorem planeDiscretePairing_add_right (k : ℕ)
    (v w z : planeDiscreteCarrier) :
    planeDiscretePairing k v (w + z) =
      planeDiscretePairing k v w + planeDiscretePairing k v z := by
  simp only [planeDiscretePairing, Finsupp.sum, Finsupp.add_apply]
  simp only [mul_add, Finset.sum_add_distrib]

theorem planeDiscretePairing_smul_right (k : ℕ)
    (v w : planeDiscreteCarrier) (c : ℂ) :
    planeDiscretePairing k v (c • w) =
      c * planeDiscretePairing k v w := by
  simp only [planeDiscretePairing, Finsupp.sum, Finsupp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem planeDiscretePairing_add_left (k : ℕ)
    (v w z : planeDiscreteCarrier) :
    planeDiscretePairing k (v + w) z =
      planeDiscretePairing k v z + planeDiscretePairing k w z := by
  unfold planeDiscretePairing
  rw [Finsupp.sum_add_index'
    (fun i => by simp)
    (fun i a b => by simp [star_add]; ring)]

theorem planeDiscretePairing_smul_left (k : ℕ)
    (v w : planeDiscreteCarrier) (c : ℂ) :
    planeDiscretePairing k (c • v) w =
      star c * planeDiscretePairing k v w := by
  unfold planeDiscretePairing
  rw [Finsupp.sum_smul_index' (fun i => by simp)]
  simp only [Finsupp.sum, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem planeDiscretePairing_zero_left (k : ℕ)
    (v : planeDiscreteCarrier) : planeDiscretePairing k 0 v = 0 := by
  simp [planeDiscretePairing]

@[simp] theorem planeDiscretePairing_zero_right (k : ℕ)
    (v : planeDiscreteCarrier) : planeDiscretePairing k v 0 = 0 := by
  simp [planeDiscretePairing]

@[simp] theorem planeDiscretePairing_neg_left (k : ℕ)
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k (-v) w = -planeDiscretePairing k v w := by
  have h := planeDiscretePairing_smul_left k v w (-1)
  simpa using h

@[simp] theorem planeDiscretePairing_neg_right (k : ℕ)
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k v (-w) = -planeDiscretePairing k v w := by
  have h := planeDiscretePairing_smul_right k v w (-1)
  simpa using h

theorem planeDiscretePairing_conj_symm (k : ℕ)
    (v w : planeDiscreteCarrier) :
    star (planeDiscretePairing k v w) = planeDiscretePairing k w v := by
  classical
  unfold planeDiscretePairing
  rw [Finsupp.sum_of_support_subset v (Finset.subset_union_left)
    (fun i z => star z * (planeDiscreteNormWeight k i.2 : ℂ) * w i)
    (fun i hi => by simp),
    Finsupp.sum_of_support_subset w (Finset.subset_union_right)
    (fun i z => star z * (planeDiscreteNormWeight k i.2 : ℂ) * v i)
    (fun i hi => by simp)]
  simp only [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

private theorem planeDiscretePairing_invariant_of_basis (k : ℕ)
    (A : Module.End ℂ planeDiscreteCarrier)
    (hb : ∀ s n t l,
      planeDiscretePairing k (A (planeDiscreteBasis s n))
        (A (planeDiscreteBasis t l)) =
      planeDiscretePairing k (planeDiscreteBasis s n)
        (planeDiscreteBasis t l))
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k (A v) (A w) = planeDiscretePairing k v w := by
  induction v using Finsupp.induction_linear with
  | zero =>
      simp [planeDiscretePairing]
  | add v v' ih ih' =>
      rw [map_add, planeDiscretePairing_add_left,
        planeDiscretePairing_add_left, ih, ih']
  | single i c =>
      induction w using Finsupp.induction_linear with
      | zero => simp [planeDiscretePairing]
      | add w w' ih ih' =>
          rw [map_add, planeDiscretePairing_add_right,
            planeDiscretePairing_add_right, ih, ih']
      | single j d =>
          rcases i with ⟨s, n⟩
          rcases j with ⟨t, l⟩
          have hi : Finsupp.single (s, n) c =
              c • planeDiscreteBasis s n := by
            simp [planeDiscreteBasis]
          have hj : Finsupp.single (t, l) d =
              d • planeDiscreteBasis t l := by
            simp [planeDiscreteBasis]
          rw [hi, hj, map_smul, map_smul,
            planeDiscretePairing_smul_left, planeDiscretePairing_smul_right,
            planeDiscretePairing_smul_left, planeDiscretePairing_smul_right,
            hb]

/-- The coordinate reflection preserves the positive Hermitian form. -/
theorem planeDiscretePairing_reflection (k : ℕ) (hk : 0 < k)
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k
      (planeDiscreteCompactAction k hk planeOriginalPlaneReflection v)
      (planeDiscreteCompactAction k hk planeOriginalPlaneReflection w) =
    planeDiscretePairing k v w := by
  apply planeDiscretePairing_invariant_of_basis k _ _ v w
  intro s n t l
  rw [planeDiscreteCompactAction_reflection_eq k hk,
    planeDiscreteReflection_basis, planeDiscreteReflection_basis,
    planeDiscretePairing_basis, planeDiscretePairing_basis]
  cases s <;> cases t <;> by_cases hn : n = l <;> simp [hn]

private def planeDiscreteCircleCoefficient (s : Bool) (t : ℝ) : ℂ :=
  if s then (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)
  else (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)

private theorem planeDiscreteCircleCoefficient_unit (s : Bool) (t : ℝ) :
    star (planeDiscreteCircleCoefficient s t) *
      planeDiscreteCircleCoefficient s t = 1 := by
  have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  cases s with
  | false =>
      dsimp [planeDiscreteCircleCoefficient]
      calc
        star ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) *
            ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) =
            (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 := by
          simp only [Complex.star_def, map_sub, map_mul,
            Complex.conj_ofReal, Complex.conj_I]
          ring_nf
          simp [Complex.I_sq]
        _ = 1 := h
  | true =>
      dsimp [planeDiscreteCircleCoefficient]
      calc
        star ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) *
            ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) =
            (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 := by
          simp only [Complex.star_def, map_add, map_mul,
            Complex.conj_ofReal, Complex.conj_I]
          ring_nf
          simp [Complex.I_sq]
        _ = 1 := h

private theorem planeDiscreteCompactAction_circle_basis (k : ℕ) (hk : 0 < k)
    (s : Bool) (n : ℕ) (t : ℝ) :
    planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)
      (planeDiscreteBasis s n) =
    planeDiscreteCircleCoefficient s t ^ (k + 2 * n) •
      planeDiscreteBasis s n := by
  cases s with
  | false =>
      simpa only [planeDiscreteCircleCoefficient, Bool.false_eq_true, if_false]
        using planeDiscreteCompactAction_negative_circle k hk n t
  | true =>
      simpa only [planeDiscreteCircleCoefficient, if_true]
        using planeDiscreteCompactAction_positive_circle k hk n t

/-- Every circle rotation preserves the positive Hermitian form. -/
theorem planeDiscretePairing_circle (k : ℕ) (hk : 0 < k)
    (t : ℝ) (v w : planeDiscreteCarrier) :
    planeDiscretePairing k
      (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) v)
      (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) w) =
    planeDiscretePairing k v w := by
  apply planeDiscretePairing_invariant_of_basis k _ _ v w
  intro s n u l
  rw [planeDiscreteCompactAction_circle_basis k hk s n t,
    planeDiscreteCompactAction_circle_basis k hk u l t,
    planeDiscretePairing_smul_left, planeDiscretePairing_smul_right,
    planeDiscretePairing_basis]
  by_cases h : (s, n) = (u, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [ite_true]
    rw [← mul_assoc, star_pow, ← mul_pow,
      planeDiscreteCircleCoefficient_unit, one_pow, one_mul]
  · simp [h]

/-- The actual orthogonal-plane action preserves the positive Hermitian form. -/
theorem planeDiscretePairing_compact_invariant (k : ℕ) (hk : 0 < k)
    (g : planeOriginalPlaneCompact) (v w : planeDiscreteCarrier) :
    planeDiscretePairing k (planeDiscreteCompactAction k hk g v)
      (planeDiscreteCompactAction k hk g w) =
    planeDiscretePairing k v w := by
  obtain ⟨t, hg | hg⟩ := planeDiscreteCircleRotation_or_reflection g
  · rw [hg]
    exact planeDiscretePairing_circle k hk t v w
  · rw [hg, map_mul]
    change planeDiscretePairing k
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection
          (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) v))
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection
          (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) w)) = _
    rw [planeDiscretePairing_reflection k hk, planeDiscretePairing_circle k hk]

private theorem planeDiscretePairing_E_F_basis (k : ℕ)
    (s t : Bool) (n l : ℕ) :
    planeDiscretePairing k
      (planeDiscreteE k (planeDiscreteBasis s n))
      (planeDiscreteBasis t l) =
    -planeDiscretePairing k (planeDiscreteBasis s n)
      (planeDiscreteF k (planeDiscreteBasis t l)) := by
  cases s with
  | true =>
      cases t with
      | true =>
          cases l with
          | zero =>
              simp [planeDiscreteE_positive, planeDiscreteF_positive_zero,
                planeDiscretePairing_basis]
          | succ l =>
              by_cases h : n = l
              · subst l
                exact planeDiscrete_positive_ladder_adjoint_basis k n
              · simp [planeDiscreteE_positive, planeDiscreteF_positive_succ,
                  planeDiscretePairing_basis, planeDiscretePairing_basis_smul_right,
                  h]
      | false =>
          simp [planeDiscreteE_positive, planeDiscreteF_negative,
            planeDiscretePairing_basis]
  | false =>
      cases t with
      | true =>
          cases n <;> cases l <;>
            simp [planeDiscreteE_negative_zero, planeDiscreteE_negative_succ,
              planeDiscretePairing_basis_smul_left,
              planeDiscretePairing_basis_smul_right,
              planeDiscreteF_positive_zero, planeDiscreteF_positive_succ]
      | false =>
          cases n with
          | zero =>
              simp [planeDiscreteE_negative_zero, planeDiscreteF_negative,
                planeDiscretePairing_basis]
          | succ n =>
              by_cases h : n = l
              · subst l
                exact planeDiscrete_negative_ladder_adjoint_basis k n
              · simp [planeDiscreteE_negative_succ, planeDiscreteF_negative,
                  planeDiscretePairing_basis, planeDiscretePairing_basis_smul_left,
                  h]

private theorem planeDiscretePairing_adjoint_of_basis (k : ℕ)
    (A B : Module.End ℂ planeDiscreteCarrier)
    (hb : ∀ s n t l,
      planeDiscretePairing k (A (planeDiscreteBasis s n))
        (planeDiscreteBasis t l) =
      -planeDiscretePairing k (planeDiscreteBasis s n)
        (B (planeDiscreteBasis t l)))
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k (A v) w =
      -planeDiscretePairing k v (B w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' ih ih' =>
      rw [map_add, planeDiscretePairing_add_left,
        planeDiscretePairing_add_left, ih, ih']
      ring
  | single i c =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add w w' ih ih' =>
          rw [map_add, planeDiscretePairing_add_right,
            planeDiscretePairing_add_right, ih, ih']
          ring
      | single j d =>
          rcases i with ⟨s, n⟩
          rcases j with ⟨t, l⟩
          have hi : Finsupp.single (s, n) c =
              c • planeDiscreteBasis s n := by
            simp [planeDiscreteBasis]
          have hj : Finsupp.single (t, l) d =
              d • planeDiscreteBasis t l := by
            simp [planeDiscreteBasis]
          rw [hi, hj, map_smul, map_smul,
            planeDiscretePairing_smul_left, planeDiscretePairing_smul_right,
            planeDiscretePairing_smul_left, planeDiscretePairing_smul_right,
            hb]
          ring

/-- The two noncompact ladder operators are negative formal adjoints on
the entire algebraic plane module. -/
theorem planeDiscretePairing_E_F (k : ℕ)
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k (planeDiscreteE k v) w =
      -planeDiscretePairing k v (planeDiscreteF k w) :=
  planeDiscretePairing_adjoint_of_basis k _ _
    (fun s n t l => planeDiscretePairing_E_F_basis k s t n l) v w

theorem planeDiscretePairing_F_E (k : ℕ)
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k (planeDiscreteF k v) w =
      -planeDiscretePairing k v (planeDiscreteE k w) := by
  have h := congrArg star (planeDiscretePairing_E_F k w v)
  simp only [planeDiscretePairing_conj_symm, star_neg] at h
  rw [h]
  abel

/-- The compact Cartan operator is formally self-adjoint. -/
theorem planeDiscretePairing_H (k : ℕ)
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k (planeDiscreteH k v) w =
      planeDiscretePairing k v (planeDiscreteH k w) := by
  have hcomm (u : planeDiscreteCarrier) :
      planeDiscreteH k u =
        planeDiscreteE k (planeDiscreteF k u) -
          planeDiscreteF k (planeDiscreteE k u) := by
    have h := congrArg (fun A : Module.End ℂ planeDiscreteCarrier => A u)
      (planeDiscreteE_F k)
    simpa [LinearMap.sub_apply, LinearMap.comp_apply] using h.symm
  calc
    planeDiscretePairing k (planeDiscreteH k v) w =
        planeDiscretePairing k
          (planeDiscreteE k (planeDiscreteF k v) -
            planeDiscreteF k (planeDiscreteE k v)) w := by rw [hcomm]
    _ = planeDiscretePairing k v
          (planeDiscreteE k (planeDiscreteF k w) -
            planeDiscreteF k (planeDiscreteE k w)) := by
        simp only [sub_eq_add_neg, planeDiscretePairing_add_left,
          planeDiscretePairing_add_right, planeDiscretePairing_neg_left,
          planeDiscretePairing_neg_right,
          planeDiscretePairing_E_F, planeDiscretePairing_F_E]
        ring
    _ = planeDiscretePairing k v (planeDiscreteH k w) := by rw [← hcomm]

/-- The positive definite Hermitian form of the algebraic plane module,
viewed as an inner-product structure before completion. -/
@[instance_reducible]
def planeDiscreteInnerCore (k : ℕ) (hk : 0 < k) :
    InnerProductSpace.Core ℂ planeDiscreteCarrier where
  inner := planeDiscretePairing k
  conj_inner_symm v w := by
    simpa only [Complex.star_def] using planeDiscretePairing_conj_symm k w v
  re_inner_nonneg v := by
    change 0 ≤ (planeDiscretePairing k v v).re
    rw [planeDiscretePairing_self]
    simpa using planeDiscreteEnergy_nonneg k hk v
  add_left v w z := planeDiscretePairing_add_left k v w z
  smul_left v w c := by
    simpa only [Complex.star_def] using planeDiscretePairing_smul_left k v w c
  definite v hv := by
    by_contra hn
    have hp := planeDiscretePairing_self_pos k hk v hn
    change planeDiscretePairing k v v = 0 at hv
    rw [hv] at hp
    norm_num at hp

end ClassicalFPP.SectionFour.RealPlane
