import ClassicalFPP.SectionFiveQuaternionicCompactLine
import ClassicalFPP.SectionFiveContents
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The actual inducing coefficient and its restriction to the compact diagonal factors. -/

noncomputable section
open scoped Quaternion TensorProduct

namespace ClassicalFPP.SectionFive

variable {s m : ℕ}

/-- The external tensor of the quaternionic line coefficients, with the
trivial action on the original compact factor `Sp(m)`. -/
def quaternionicResidualInducingCoefficient (lam : Weight s) (x : Fin s → ℝ) :
    Representation ℂ ((Fin s → ℍˣ) × endQuaternionUnitaryGroup m)
      (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) where
  toFun g := PiTensorProduct.map fun i ↦ quaternionicLineComplexInducing (lam i) (x i) (g.1 i)
  map_one' := by
    change PiTensorProduct.map (fun i ↦ quaternionicLineComplexInducing (lam i) (x i) (1 : ℍˣ)) = 1
    simp only [map_one]
    exact PiTensorProduct.map_one
  map_mul' g h := by
    change PiTensorProduct.map (fun i ↦
      quaternionicLineComplexInducing (lam i) (x i) (g.1 i * h.1 i)) = _
    simp only [map_mul]
    exact PiTensorProduct.map_mul _ _

/-- The compact restriction on exactly the factors used by the faithful
diagonal embedding into `Sp(s+m) × Sp(s)`. -/
def quaternionicResidualCompactCoefficient (lam : Weight s) (x : Fin s → ℝ) :
    Representation ℂ ((Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m)
      (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  (quaternionicResidualInducingCoefficient (m := m) lam x).comp
    (({ toFun := fun g i ↦ quaternionicCompactLineUnits (g i)
        map_one' := by funext i; exact map_one quaternionicCompactLineUnits
        map_mul' := by intro g h; funext i; exact map_mul quaternionicCompactLineUnits _ _ } :
      (Fin s → endQuaternionUnitaryGroup 1) →* (Fin s → ℍˣ)).prodMap (MonoidHom.id _))

theorem quaternionicResidualCompactCoefficient_apply (lam : Weight s) (x : Fin s → ℝ)
    (g : (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m) :
    quaternionicResidualCompactCoefficient lam x g = PiTensorProduct.map
      (fun i ↦ quaternionicLineComplexSymmetricPower (lam i)
        (quaternionicCompactLineUnits (g.1 i))) := by
  change PiTensorProduct.map (fun i ↦ quaternionicLineComplexInducing (lam i) (x i)
    (quaternionicCompactLineUnits (g.1 i))) = _
  congr 1
  funext i
  rw [quaternionicLineComplexInducing_eq]
  have hχ : quaternionicReducedNormPower (x i)
      (quaternionicCompactLineUnits (g.1 i)) = 1 := by
    rw [quaternionicReducedNormPower_apply, quaternionicCompactLineUnits_norm]
    simp
  rw [hχ, one_smul]

/-- All continuous inducing exponents disappear on the actual compact
diagonal factors, as equality of representations on the same space. -/
theorem quaternionicResidualCompactCoefficient_independent (lam : Weight s)
    (x y : Fin s → ℝ) :
    quaternionicResidualCompactCoefficient (m := m) lam x =
      quaternionicResidualCompactCoefficient lam y := by
  apply MonoidHom.ext
  intro g
  rw [quaternionicResidualCompactCoefficient_apply, quaternionicResidualCompactCoefficient_apply]

/-- The tensor of the distinguished nonzero line vectors. -/
def quaternionicResidualCoefficientHighest (lam : Weight s) :
    ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ) :=
  PiTensorProduct.tprod ℂ (fun i ↦ quaternionicLineComplexHighest (lam i))

theorem quaternionicResidualCoefficientHighest_ne_zero (lam : Weight s) :
    quaternionicResidualCoefficientHighest lam ≠ 0 := by
  choose φ hφ using fun i : Fin s ↦ Module.Projective.exists_dual_eq_one ℂ
    (quaternionicLineComplexHighest_ne_zero (lam i))
  let F := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin s) ℂ).compLinearMap φ)
  have he : F (quaternionicResidualCoefficientHighest lam) = 1 := by
    simp only [F, quaternionicResidualCoefficientHighest, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, hφ,
      Finset.prod_const_one]
  intro hz
  rw [hz, map_zero] at he
  exact zero_ne_one he

/-- The tensor highest vector has the full inducing torus character,
including in rank zero and when some line degrees vanish. -/
theorem quaternionicResidualCoefficientHighest_torus (lam : Weight s) (x : Fin s → ℝ)
    (g : (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m)
    (hdiag : ∀ i, (quaternionComplexCoordinates
      (quaternionicCompactLineUnits (g.1 i) : ℍ)).2 = 0) :
    quaternionicResidualCompactCoefficient lam x g (quaternionicResidualCoefficientHighest lam) =
      (∏ i, (quaternionComplexCoordinates
        (quaternionicCompactLineUnits (g.1 i) : ℍ)).1 ^ lam i) •
          quaternionicResidualCoefficientHighest lam := by
  change PiTensorProduct.map (fun i ↦ quaternionicLineComplexInducing (lam i) (x i)
    (quaternionicCompactLineUnits (g.1 i)))
      (PiTensorProduct.tprod ℂ (fun i ↦ quaternionicLineComplexHighest (lam i))) = _
  rw [PiTensorProduct.map_tprod]
  simp_rw [quaternionicLineComplexHighest_torus _ _ _
    (quaternionicCompactLineUnits_norm _) (hdiag _)]
  exact (PiTensorProduct.tprod ℂ).map_smul_univ _ _

end ClassicalFPP.SectionFive
