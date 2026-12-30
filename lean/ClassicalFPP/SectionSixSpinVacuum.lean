import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PairedNegativeClifford
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-! The vacuum line in the actual exterior Clifford representation. This is
the line used to construct the half-determinant character on the spin pullback;
the comparison with the original real signature subgroup is separate. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Vacuum
variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V] [Module ℂ V]
  (b : Basis I ℂ V)
local notation "E" => ExteriorAlgebra ℂ V
local notation "Q₀" => (0 : QuadraticForm ℂ V)

private def exteriorScalarProjection : E →ₐ[ℂ] ℂ :=
  CliffordAlgebra.lift Q₀ ⟨0, fun v ↦ by simp⟩

include b

/-- The common kernel of the contraction operators is precisely the scalar line. -/
theorem exterior_common_contraction_kernel (x : E) :
    (∀ d : Module.Dual ℂ V, CliffordAlgebra.contractLeft d x = 0) ↔
      ∃ c : ℂ, x = algebraMap ℂ E c := by
  constructor
  · intro hx
    let R : Module.End ℂ E := LinearMap.mulRight ℂ x
    have hd (d : Module.Dual ℂ V) (y : E) :
        CliffordAlgebra.contractLeft d (y * x) = CliffordAlgebra.contractLeft d y * x := by
      induction y using CliffordAlgebra.left_induction with
      | algebraMap c =>
        rw [CliffordAlgebra.contractLeft_algebraMap_mul, hx, mul_zero,
          CliffordAlgebra.contractLeft_algebraMap, zero_mul]
      | add y z hy hz => simp only [add_mul, map_add, hy, hz]
      | ι_mul v y hy =>
        simp only [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, hy, sub_mul, smul_mul_assoc]
    let A : Subalgebra ℂ (Module.End ℂ E) := Subalgebra.centralizer ℂ {R}
    have hA : A = ⊤ := by
      apply exteriorEndo_subalgebra_eq_top b
      · intro i
        rw [Subalgebra.mem_centralizer_iff]
        intro f hf
        have hfR : f = R := Set.mem_singleton_iff.mp hf
        subst f
        apply LinearMap.ext
        intro y
        exact mul_assoc (ExteriorAlgebra.ι ℂ (b i)) y x
      · intro i
        rw [Subalgebra.mem_centralizer_iff]
        intro f hf
        have hfR : f = R := Set.mem_singleton_iff.mp hf
        subst f
        apply LinearMap.ext
        intro y
        exact (hd (b.coord i) y).symm
    let P : Module.End ℂ E := (Algebra.linearMap ℂ E).comp (exteriorScalarProjection (V := V)).toLinearMap
    have hP : P ∈ A := by rw [hA]; trivial
    have hc : R * P = P * R := ((Subalgebra.mem_centralizer_iff ℂ).mp hP) R (Set.mem_singleton R)
    have he := congrArg (fun f : Module.End ℂ E ↦ f 1) hc
    refine ⟨exteriorScalarProjection x, ?_⟩
    change algebraMap ℂ E (exteriorScalarProjection (1 : E)) * x =
      algebraMap ℂ E (exteriorScalarProjection ((1 : E) * x)) at he
    simpa only [map_one, one_mul] using he
  · rintro ⟨c, rfl⟩ d
    exact CliffordAlgebra.contractLeft_algebraMap (Q := Q₀) d c
end Vacuum

def spinPolarizationContraction (n : ℕ) :
    (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ) :=
  ∑ i : Fin n, (LinearMap.proj i).smulRight ((Pi.basisFun ℂ (Fin n)).coord i)

theorem spinPolarizationContraction_apply (n : ℕ) (x y : Fin n → ℂ) :
    spinPolarizationContraction n x y = ∑ i, x i * y i := by
  simp [spinPolarizationContraction, LinearMap.sum_apply, smul_eq_mul, Basis.coord_apply]

theorem spinPolarizationContraction_surjective (n : ℕ) :
    Function.Surjective (spinPolarizationContraction n) := by
  intro d
  refine ⟨fun i ↦ d (Pi.basisFun ℂ (Fin n) i), ?_⟩
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro i
  rw [spinPolarizationContraction_apply]
  simp [Pi.basisFun_apply, Pi.single_apply]

def spinPolarizationForm (n : ℕ) : QuadraticForm ℂ ((Fin n → ℂ) × (Fin n → ℂ)) :=
  ∑ i : Fin n, QuadraticMap.linMulLin
    ((LinearMap.proj i).comp (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)))
    ((LinearMap.proj i).comp (LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)))

def spinPolarizationCliffordAction (n : ℕ) :
    CliffordAlgebra (spinPolarizationForm n) →ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  cliffordSpinExteriorAction (spinPolarizationForm n)
    (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ))
    ((spinPolarizationContraction n).comp (LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))) 0
    (by
      intro x
      simp only [spinPolarizationForm, sum_apply, QuadraticMap.linMulLin_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply]
      rw [spinPolarizationContraction_apply]
      simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _)

theorem spinPolarizationCliffordAction_annihilator (n : ℕ) (d : Fin n → ℂ) :
    spinPolarizationCliffordAction n (CliffordAlgebra.ι (spinPolarizationForm n) (0, d)) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin n → ℂ))) (spinPolarizationContraction n d) := by
  rw [spinPolarizationCliffordAction, cliffordSpinExteriorAction_ι]
  simp [exteriorCreationContraction]

/-- An invertible Clifford element that preserves the annihilator
polarization acts on the vacuum line by a nonzero scalar. -/
theorem cliffordPolarization_vacuum_scalar (n : ℕ) (s : (CliffordAlgebra (spinPolarizationForm n))ˣ)
    (hnormal : ∀ d : Fin n → ℂ, ∃ e : Fin n → ℂ,
      ((s⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) *
        CliffordAlgebra.ι (spinPolarizationForm n) (0, d) * (s : CliffordAlgebra (spinPolarizationForm n)) =
          CliffordAlgebra.ι (spinPolarizationForm n) (0, e)) :
    ∃ c : ℂ, c ≠ 0 ∧ spinPolarizationCliffordAction n (s : CliffordAlgebra (spinPolarizationForm n)) 1 =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) c := by
  let Q := spinPolarizationForm n
  let F := spinPolarizationCliffordAction n
  have hs : (s : CliffordAlgebra Q) * (s⁻¹ : (CliffordAlgebra Q)ˣ) = 1 :=
    s.mul_inv
  have hsi : (s⁻¹ : (CliffordAlgebra Q)ˣ) * (s : CliffordAlgebra Q) = 1 :=
    s.inv_mul
  have hker (d : Module.Dual ℂ (Fin n → ℂ)) :
      CliffordAlgebra.contractLeft d (F (s : CliffordAlgebra Q) 1) = 0 := by
    obtain ⟨d, rfl⟩ := spinPolarizationContraction_surjective n d
    obtain ⟨e, he⟩ := hnormal d
    have h := congrArg (fun x : CliffordAlgebra Q ↦ (s : CliffordAlgebra Q) * x) he
    have hc : CliffordAlgebra.ι Q (0, d) * (s : CliffordAlgebra Q) =
        (s : CliffordAlgebra Q) * CliffordAlgebra.ι Q (0, e) := by
      simpa only [← mul_assoc, hs, one_mul] using h
    have hop := congrArg (fun x : CliffordAlgebra Q ↦ F x 1) hc
    simp only [F, Q, map_mul, Module.End.mul_apply, spinPolarizationCliffordAction_annihilator,
      CliffordAlgebra.contractLeft_one, map_zero] at hop
    exact hop
  obtain ⟨c, hc⟩ := (exterior_common_contraction_kernel (Pi.basisFun ℂ (Fin n)) _).mp hker
  refine ⟨c, ?_, hc⟩
  intro hz
  have hx : F (s : CliffordAlgebra Q) 1 = 0 := by rw [hc, hz, map_zero]
  have hu : F (s⁻¹ : (CliffordAlgebra Q)ˣ) * F (s : CliffordAlgebra Q) = 1 := by rw [← map_mul, hsi, map_one]
  have h := congrArg (fun f : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) ↦ f 1) hu
  simp only [Module.End.mul_apply, hx, map_zero, Module.End.one_apply] at h
  exact one_ne_zero h.symm

private def cliffordPreservesAnnihilator (n : ℕ) (s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : Prop :=
  ∀ d : Fin n → ℂ, ∃ e : Fin n → ℂ,
    ((s⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) *
      CliffordAlgebra.ι (spinPolarizationForm n) (0, d) * (s : CliffordAlgebra (spinPolarizationForm n)) =
        CliffordAlgebra.ι (spinPolarizationForm n) (0, e)

private theorem cliffordPreservesAnnihilator_mul (n : ℕ)
    {s t : (CliffordAlgebra (spinPolarizationForm n))ˣ}
    (hs : cliffordPreservesAnnihilator n s) (ht : cliffordPreservesAnnihilator n t) :
    cliffordPreservesAnnihilator n (s * t) := by
  intro d
  obtain ⟨e, he⟩ := hs d
  obtain ⟨f, hf⟩ := ht e
  refine ⟨f, ?_⟩
  rw [mul_inv_rev]
  change (((t⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) *
    ((s⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n))) *
      CliffordAlgebra.ι (spinPolarizationForm n) (0, d) *
        ((s : CliffordAlgebra (spinPolarizationForm n)) * (t : CliffordAlgebra (spinPolarizationForm n))) = _
  calc
    _ = ((t⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) *
      (((s⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) *
        CliffordAlgebra.ι (spinPolarizationForm n) (0, d) * (s : CliffordAlgebra (spinPolarizationForm n))) *
          (t : CliffordAlgebra (spinPolarizationForm n)) := by noncomm_ring
    _ = _ := by rw [he, hf]

/-- The normalizer of the annihilator polarization in the Clifford unit group. -/
def cliffordAnnihilatorNormalizer (n : ℕ) : Subgroup ((CliffordAlgebra (spinPolarizationForm n))ˣ) where
  carrier s := cliffordPreservesAnnihilator n s ∧ cliffordPreservesAnnihilator n s⁻¹
  one_mem' := by
    have h : cliffordPreservesAnnihilator n 1 := by
      intro d
      exact ⟨d, by simp⟩
    exact ⟨h, by simpa only [inv_one] using h⟩
  mul_mem' {s t} hs ht :=
    ⟨cliffordPreservesAnnihilator_mul n hs.1 ht.1,
      by simpa only [mul_inv_rev] using cliffordPreservesAnnihilator_mul n ht.2 hs.2⟩
  inv_mem' {s} hs := ⟨hs.2, by simpa only [inv_inv] using hs.1⟩

def cliffordVacuumCoefficient (n : ℕ) (s : cliffordAnnihilatorNormalizer n) : ℂ :=
  exteriorScalarProjection
    (spinPolarizationCliffordAction n
      ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) 1)

theorem cliffordVacuumCoefficient_spec (n : ℕ) (s : cliffordAnnihilatorNormalizer n) :
    cliffordVacuumCoefficient n s ≠ 0 ∧
      spinPolarizationCliffordAction n
        ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) 1 =
          algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) (cliffordVacuumCoefficient n s) := by
  obtain ⟨c, hc0, hc⟩ := cliffordPolarization_vacuum_scalar n s.val s.property.1
  have he : cliffordVacuumCoefficient n s = c := by
    unfold cliffordVacuumCoefficient
    rw [hc]
    simpa using (exteriorScalarProjection (V := Fin n → ℂ)).commutes c
  simpa only [he] using (show c ≠ 0 ∧
    spinPolarizationCliffordAction n
      ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) 1 =
        algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) c from ⟨hc0, hc⟩)

/-- The vacuum scalar is an actual character of the Clifford normalizer. Its restriction to the original real Spin pullback is used below. -/
def cliffordVacuumCharacter (n : ℕ) : cliffordAnnihilatorNormalizer n →* ℂˣ where
  toFun s := Units.mk0 (cliffordVacuumCoefficient n s) (cliffordVacuumCoefficient_spec n s).1
  map_one' := by
    apply Units.ext
    change exteriorScalarProjection
      (spinPolarizationCliffordAction n (1 : CliffordAlgebra (spinPolarizationForm n)) 1) = 1
    have h1 : spinPolarizationCliffordAction n (1 : CliffordAlgebra (spinPolarizationForm n)) =
        (1 : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))) := map_one _
    rw [h1]
    change exteriorScalarProjection (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) = 1
    exact map_one _
  map_mul' s t := by
    apply Units.ext
    change cliffordVacuumCoefficient n (s * t) = cliffordVacuumCoefficient n s * cliffordVacuumCoefficient n t
    let F := spinPolarizationCliffordAction n
    have hst :
        F ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n))
          (F ((t : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) 1) =
        algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))
          (cliffordVacuumCoefficient n s * cliffordVacuumCoefficient n t) := by
      calc
        _ = F ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n))
          (cliffordVacuumCoefficient n t • (1 : ExteriorAlgebra ℂ (Fin n → ℂ))) := by
            rw [(cliffordVacuumCoefficient_spec n t).2, Algebra.algebraMap_eq_smul_one]
        _ = cliffordVacuumCoefficient n t •
          F ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) 1 := map_smul _ _ _
        _ = cliffordVacuumCoefficient n t • algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) (cliffordVacuumCoefficient n s) := by
          rw [(cliffordVacuumCoefficient_spec n s).2]
        _ = _ := by
          rw [Algebra.smul_def, ← map_mul]
          congr 1
          exact mul_comm _ _
    change exteriorScalarProjection
      (F (((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) *
        ((t : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n))) 1) = _
    rw [map_mul, Module.End.mul_apply, hst]
    simpa using (exteriorScalarProjection (V := Fin n → ℂ)).commutes
      (cliffordVacuumCoefficient n s * cliffordVacuumCoefficient n t)

theorem cliffordVacuumCharacter_scalar_neg_one (n : ℕ) (s : cliffordAnnihilatorNormalizer n)
    (hs : ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) = -1) :
    (cliffordVacuumCharacter n s : ℂ) = -1 := by
  change exteriorScalarProjection
    (spinPolarizationCliffordAction n
      ((s : (CliffordAlgebra (spinPolarizationForm n))ˣ) : CliffordAlgebra (spinPolarizationForm n)) 1) = -1
  rw [hs]
  have hF : spinPolarizationCliffordAction n (-1) =
      (-1 : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))) := by
    simp only [map_neg, map_one]
  rw [hF]
  change exteriorScalarProjection (-(1 : ExteriorAlgebra ℂ (Fin n → ℂ))) = -1
  rw [map_neg, map_one]

end ClassicalFPP.SectionSix
