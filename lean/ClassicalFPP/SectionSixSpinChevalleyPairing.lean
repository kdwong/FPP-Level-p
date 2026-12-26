import ClassicalFPP.SectionSixSpinUnitaryExterior
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Determinant

/-! The invariant exterior pairing for the original real Spin action. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private def spinCoordinateContraction (n : ℕ) (i : Fin n) :
    Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  CliffordAlgebra.contractLeft ((Pi.basisFun ℂ (Fin n)).coord i)

private def spinContractionWord (n : ℕ) (l : List (Fin n)) :
    Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  (l.map (spinCoordinateContraction n)).prod

private theorem spinCoordinateContraction_anticommute (n : ℕ) (i j : Fin n) :
    spinCoordinateContraction n i * spinCoordinateContraction n j =
      -(spinCoordinateContraction n j * spinCoordinateContraction n i) := by
  apply LinearMap.ext
  intro x
  exact CliffordAlgebra.contractLeft_comm _ _ x

private theorem spinCoordinateContraction_square (n : ℕ) (i : Fin n) :
    spinCoordinateContraction n i * spinCoordinateContraction n i = 0 := by
  apply LinearMap.ext
  intro x
  exact CliffordAlgebra.contractLeft_contractLeft _ x

private theorem spinContractionWord_move (n : ℕ) (l : List (Fin n)) (i : Fin n) :
    spinContractionWord n l * spinCoordinateContraction n i =
      (-1 : ℂ) ^ l.length • (spinCoordinateContraction n i * spinContractionWord n l) := by
  induction l with
  | nil => simp [spinContractionWord]
  | cons j l ih =>
    change (spinCoordinateContraction n j * spinContractionWord n l) * spinCoordinateContraction n i =
      (-1 : ℂ) ^ (l.length + 1) •
        (spinCoordinateContraction n i * (spinCoordinateContraction n j * spinContractionWord n l))
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, spinCoordinateContraction_anticommute]
    have hneg : -(spinCoordinateContraction n i * spinCoordinateContraction n j) * spinContractionWord n l =
        -(spinCoordinateContraction n i * (spinCoordinateContraction n j * spinContractionWord n l)) :=
      (_root_.neg_mul (spinCoordinateContraction n i * spinCoordinateContraction n j)
        (spinContractionWord n l)).trans
        (congrArg Neg.neg (_root_.mul_assoc (spinCoordinateContraction n i)
          (spinCoordinateContraction n j) (spinContractionWord n l)))
    rw [hneg, pow_succ, mul_smul, neg_one_smul]

private theorem spinContractionWord_mul_zero (n : ℕ) (l : List (Fin n)) (i : Fin n)
    (hi : i ∈ l) : spinContractionWord n l * spinCoordinateContraction n i = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    change (spinCoordinateContraction n j * spinContractionWord n l) * spinCoordinateContraction n i = 0
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [mul_assoc, spinContractionWord_move, mul_smul_comm, ← mul_assoc,
        spinCoordinateContraction_square, zero_mul, smul_zero]
    · rw [mul_assoc, ih hi, mul_zero]

/-- Contraction by all coordinate covectors, with the first coordinate
contracted first. Its values lie in the original exterior algebra. -/
def spinTopContraction (n : ℕ) : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  spinContractionWord n (List.finRange n).reverse

theorem spinTopContraction_contract (n : ℕ) (d : Module.Dual ℂ (Fin n → ℂ))
    (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinTopContraction n (CliffordAlgebra.contractLeft d x) = 0 := by
  have hd : d = ∑ i : Fin n, d (Pi.basisFun ℂ (Fin n) i) • (Pi.basisFun ℂ (Fin n)).coord i := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    simp [Pi.basisFun_apply, Pi.single_apply]
  have hzero (i : Fin n) : spinTopContraction n * spinCoordinateContraction n i = 0 :=
    spinContractionWord_mul_zero n (List.finRange n).reverse i (by simp)
  rw [hd]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg (fun T : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) ↦ T x) (hzero i)
  simpa only [Module.End.mul_apply, LinearMap.zero_apply, spinCoordinateContraction, smul_zero] using
    congrArg (fun y : ExteriorAlgebra ℂ (Fin n → ℂ) ↦ d (Pi.basisFun ℂ (Fin n) i) • y) h

private def spinWedgeWord (n : ℕ) (l : List (Fin n)) : ExteriorAlgebra ℂ (Fin n → ℂ) :=
  (l.map fun i ↦ ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin n) i)).prod

private theorem spinCoordinateContraction_word_notMem (n : ℕ) (i : Fin n) (l : List (Fin n))
    (hi : i ∉ l) : spinCoordinateContraction n i (spinWedgeWord n l) = 0 := by
  induction l with
  | nil => simp [spinCoordinateContraction, spinWedgeWord]
  | cons j l ih =>
    have hji : j ≠ i := fun h ↦ hi (List.mem_cons.mpr (Or.inl h.symm))
    have hil : i ∉ l := fun h ↦ hi (List.mem_cons.mpr (Or.inr h))
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin n → ℂ)))
      ((Pi.basisFun ℂ (Fin n)).coord i)
        (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin n) j) * spinWedgeWord n l) = 0
    rw [CliffordAlgebra.contractLeft_ι_mul]
    have hcoord : (Pi.basisFun ℂ (Fin n)).coord i (Pi.basisFun ℂ (Fin n) j) = 0 := by simp [hji]
    rw [hcoord, zero_smul, show CliffordAlgebra.contractLeft ((Pi.basisFun ℂ (Fin n)).coord i)
      (spinWedgeWord n l) = 0 from ih hil, mul_zero, sub_zero]

private theorem spinContractionWord_wedgeWord (n : ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    spinContractionWord n l.reverse (spinWedgeWord n l) = 1 := by
  induction l with
  | nil => simp [spinContractionWord, spinWedgeWord]
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hc : spinCoordinateContraction n i (spinWedgeWord n (i :: l)) = spinWedgeWord n l := by
      change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin n → ℂ)))
        ((Pi.basisFun ℂ (Fin n)).coord i)
          (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin n) i) * spinWedgeWord n l) = _
      rw [CliffordAlgebra.contractLeft_ι_mul,
        show CliffordAlgebra.contractLeft ((Pi.basisFun ℂ (Fin n)).coord i) (spinWedgeWord n l) = 0
          from spinCoordinateContraction_word_notMem n i l hi]
      simp
    have hprod : spinContractionWord n (i :: l).reverse =
        spinContractionWord n l.reverse * spinCoordinateContraction n i := by
      simp [spinContractionWord, List.reverse_cons, List.map_append, List.prod_append]
    rw [hprod]
    rw [Module.End.mul_apply, hc, ih hl']

def spinTopVector (n : ℕ) : ExteriorAlgebra ℂ (Fin n → ℂ) :=
  spinWedgeWord n (List.finRange n)

theorem spinTopContraction_topVector (n : ℕ) : spinTopContraction n (spinTopVector n) = 1 :=
  spinContractionWord_wedgeWord n (List.finRange n) (List.nodup_finRange n)

/-- The exterior pairing obtained by reversing the first factor and
contracting the product by all coordinate covectors. -/
def spinChevalleyPairing (n : ℕ) :
    ExteriorAlgebra ℂ (Fin n → ℂ) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin n → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (Fin n → ℂ) where
  toFun x :=
    { toFun y := spinTopContraction n (CliffordAlgebra.reverse x * y)
      map_add' y z := by simp [mul_add]
      map_smul' c y := by simp [mul_smul_comm] }
  map_add' x y := by ext z; simp [add_mul]
  map_smul' c x := by ext y; simp [smul_mul_assoc]

theorem spinChevalleyPairing_creation (n : ℕ) (v : Fin n → ℂ)
    (x y : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinChevalleyPairing n (ExteriorAlgebra.ι ℂ v * x) y =
      spinChevalleyPairing n x (ExteriorAlgebra.ι ℂ v * y) := by
  change spinTopContraction n (CliffordAlgebra.reverse (ExteriorAlgebra.ι ℂ v * x) * y) = _
  rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc]
  rfl

theorem spinChevalleyPairing_contraction (n : ℕ) (d : Module.Dual ℂ (Fin n → ℂ))
    (x y : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinChevalleyPairing n (CliffordAlgebra.contractLeft d x) y =
      spinChevalleyPairing n x (CliffordAlgebra.contractLeft d y) := by
  induction x using CliffordAlgebra.left_induction generalizing y with
  | algebraMap c =>
    change spinTopContraction n (CliffordAlgebra.reverse (CliffordAlgebra.contractLeft d
      (algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) c)) * y) =
        spinTopContraction n (CliffordAlgebra.reverse
          (algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) c) * CliffordAlgebra.contractLeft d y)
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, zero_mul, map_zero,
      CliffordAlgebra.reverse.commutes, ← Algebra.smul_def, map_smul, spinTopContraction_contract, smul_zero]
  | add x z hx hz =>
    simp only [map_add, LinearMap.add_apply, hx, hz]
  | ι_mul x v hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul]
    calc
      _ = d v • spinChevalleyPairing n x y -
          spinChevalleyPairing n (CliffordAlgebra.contractLeft d x) (ExteriorAlgebra.ι ℂ v * y) := by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, spinChevalleyPairing_creation]
      _ = d v • spinChevalleyPairing n x y -
          spinChevalleyPairing n x (CliffordAlgebra.contractLeft d (ExteriorAlgebra.ι ℂ v * y)) := by rw [hx]
      _ = spinChevalleyPairing n x (ExteriorAlgebra.ι ℂ v * CliffordAlgebra.contractLeft d y) := by
        rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul]
        abel
      _ = _ := (spinChevalleyPairing_creation n v x (CliffordAlgebra.contractLeft d y)).symm

theorem spinChevalleyPairing_one_top (n : ℕ) :
    spinChevalleyPairing n 1 (spinTopVector n) = 1 := by
  change spinTopContraction n (CliffordAlgebra.reverse 1 * spinTopVector n) = 1
  rw [CliffordAlgebra.reverse.map_one, one_mul, spinTopContraction_topVector]

theorem spinTopVector_eq_ιMulti (n : ℕ) :
    spinTopVector n = ExteriorAlgebra.ιMulti ℂ n (Pi.basisFun ℂ (Fin n)) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  change ((List.finRange n).map fun i ↦ ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin n) i)).prod = _
  rw [← List.ofFn_id, List.map_ofFn]
  rfl

private theorem spinChevalleyPairing_generator (n : ℕ)
    (z : (Fin n → ℂ) × (Fin n → ℂ)) (x y : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinChevalleyPairing n
        (spinPolarizationCliffordAction n (CliffordAlgebra.ι (spinPolarizationForm n) z) x) y =
      spinChevalleyPairing n x
        (spinPolarizationCliffordAction n (CliffordAlgebra.ι (spinPolarizationForm n) z) y) := by
  have hz : z = (z.1, 0) + (0, z.2) := by simp
  rw [hz, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    spinPolarizationCliffordAction_creation, spinPolarizationCliffordAction_annihilator]
  simp only [map_add, LinearMap.add_apply, LinearMap.mulLeft_apply]
  rw [spinChevalleyPairing_creation, spinChevalleyPairing_contraction]

theorem spinChevalleyPairing_clifford_adjoint (n : ℕ)
    (a : CliffordAlgebra (spinPolarizationForm n)) (x y : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinChevalleyPairing n (spinPolarizationCliffordAction n a x) y =
      spinChevalleyPairing n x (spinPolarizationCliffordAction n (CliffordAlgebra.reverse a) y) := by
  induction a using CliffordAlgebra.induction generalizing x y with
  | algebraMap c =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes]
    change spinChevalleyPairing n (c • x) y = spinChevalleyPairing n x (c • y)
    simp only [map_smul, LinearMap.smul_apply]
  | ι z =>
    rw [CliffordAlgebra.reverse_ι]
    exact spinChevalleyPairing_generator n z x y
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, ha, hb, CliffordAlgebra.reverse.map_mul,
      map_mul, Module.End.mul_apply]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

theorem realSpinPolarizationClifford_reverse (n : ℕ) (d : Fin n → ℝ)
    (a : CliffordAlgebra (realUnitarySpinForm n d)) :
    CliffordAlgebra.reverse (realSpinPolarizationClifford n d a) =
      realSpinPolarizationClifford n d (CliffordAlgebra.reverse a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap c =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes]
    change CliffordAlgebra.reverse ((algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n))) (c : ℂ)) =
      (algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n))) (c : ℂ)
    exact CliffordAlgebra.reverse.commutes _
  | ι v => rw [realSpinPolarizationClifford_ι, CliffordAlgebra.reverse_ι,
      CliffordAlgebra.reverse_ι, realSpinPolarizationClifford_ι]
  | mul a b ha hb => simp only [map_mul, CliffordAlgebra.reverse.map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem realSpinPolarization_reverse_units (n : ℕ) (d : Fin n → ℝ)
    (s : spinGroup (realUnitarySpinForm n d)) :
    CliffordAlgebra.reverse
        (realSpinPolarizationUnits n d s : CliffordAlgebra (spinPolarizationForm n)) =
      ((realSpinPolarizationUnits n d s)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) := by
  have hs : CliffordAlgebra.reverse
      (s : CliffordAlgebra (realUnitarySpinForm n d)) =
        ((s⁻¹ : spinGroup (realUnitarySpinForm n d)) : CliffordAlgebra (realUnitarySpinForm n d)) := by
    change CliffordAlgebra.reverse (s : CliffordAlgebra (realUnitarySpinForm n d)) =
      star (s : CliffordAlgebra (realUnitarySpinForm n d))
    rw [CliffordAlgebra.star_def, spinGroup.involute_eq s.property]
  calc
    _ = realSpinPolarizationClifford n d (CliffordAlgebra.reverse
        (s : CliffordAlgebra (realUnitarySpinForm n d))) := realSpinPolarizationClifford_reverse n d _
    _ = (realSpinPolarizationUnits n d s⁻¹ : CliffordAlgebra (spinPolarizationForm n)) := by rw [hs]; rfl
    _ = _ := congrArg Units.val (map_inv (realSpinPolarizationUnits n d) s)

theorem spinChevalleyPairing_realSpin_invariant (n : ℕ) (d : Fin n → ℝ)
    (s : spinGroup (realUnitarySpinForm n d)) (x y : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinChevalleyPairing n
        (spinPolarizationCliffordAction n
          (realSpinPolarizationUnits n d s : CliffordAlgebra (spinPolarizationForm n)) x)
        (spinPolarizationCliffordAction n
          (realSpinPolarizationUnits n d s : CliffordAlgebra (spinPolarizationForm n)) y) =
      spinChevalleyPairing n x y := by
  let U := realSpinPolarizationUnits n d s
  let F := spinPolarizationCliffordAction n
  have hprod : F ((U⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) :
      CliffordAlgebra (spinPolarizationForm n)) *
        F (U : CliffordAlgebra (spinPolarizationForm n)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hy : F ((U⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) :
      CliffordAlgebra (spinPolarizationForm n))
        (F (U : CliffordAlgebra (spinPolarizationForm n)) y) = y := by
    have h := congrArg (fun T : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) ↦ T y) hprod
    simpa only [Module.End.mul_apply, Module.End.one_apply] using h
  rw [spinChevalleyPairing_clifford_adjoint, realSpinPolarization_reverse_units]
  exact congrArg (spinChevalleyPairing n x) hy

end ClassicalFPP.SectionSix
