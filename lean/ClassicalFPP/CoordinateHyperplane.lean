import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Order.Hom.PowersetCard

noncomputable section

open scoped BigOperators

namespace ClassicalFPP

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Restriction to the complementary coordinates, with inverse extension by zero. -/
def coordinateHyperplaneEquiv (i₀ : I) :
    LinearMap.ker (LinearMap.proj i₀ : (I → R) →ₗ[R] R) ≃ₗ[R]
      (↥(({i₀} : Finset I)ᶜ) → R) where
  toFun v j := v.val j.val
  invFun w := ⟨fun i ↦ if hi : i = i₀ then 0 else w ⟨i, by simp [hi]⟩, by simp⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i = i₀
    · subst i
      simp [show v.val i₀ = 0 from v.property]
    · simp [hi]
  right_inv w := by
    funext j
    have hj : j.val ≠ i₀ := fun h ↦ (Finset.mem_compl.mp j.property) (Finset.mem_singleton.mpr h)
    simp [hj]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinateHyperplaneEquiv_apply (i₀ : I)
    (v : LinearMap.ker (LinearMap.proj i₀ : (I → R) →ₗ[R] R))
    (j : ↥(({i₀} : Finset I)ᶜ)) : coordinateHyperplaneEquiv i₀ v j = v.val j.val := rfl

theorem coordinateHyperplaneEquiv_symm_apply (i₀ : I) (w : ↥(({i₀} : Finset I)ᶜ) → R) (i : I) :
    ((coordinateHyperplaneEquiv i₀).symm w).val i =
      if hi : i = i₀ then 0 else w ⟨i, by simp [hi]⟩ := rfl

/-- Each complementary coordinate is the original ambient coordinate, with zero inserted on the fixed axis. -/
theorem coordinateHyperplaneEquiv_symm_basis (i₀ : I) (j : ↥(({i₀} : Finset I)ᶜ)) :
    ((coordinateHyperplaneEquiv i₀).symm (Pi.basisFun R ↥(({i₀} : Finset I)ᶜ) j)).val =
      Pi.basisFun R I j.val := by
  have hj : j.val ≠ i₀ := fun h ↦ (Finset.mem_compl.mp j.property) (Finset.mem_singleton.mpr h)
  funext i
  rw [coordinateHyperplaneEquiv_symm_apply]
  by_cases hi : i = i₀
  · subst i
    simp [hj.symm, Pi.basisFun_apply]
  · simp [hi, Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff]

/-- A diagonal quadratic form restricts to the same diagonal form on the ordered complementary coordinates. -/
def coordinateHyperplaneIsometry (w : I → R) (i₀ : I) :
    ((QuadraticMap.weightedSumSquares R w).comp
      (LinearMap.ker (LinearMap.proj i₀ : (I → R) →ₗ[R] R)).subtype).IsometryEquiv
      (QuadraticMap.weightedSumSquares R (fun j : ↥(({i₀} : Finset I)ᶜ) ↦ w j.val)) where
  toLinearEquiv := coordinateHyperplaneEquiv i₀
  map_app' v := by
    change QuadraticMap.weightedSumSquares R (fun j : ↥(({i₀} : Finset I)ᶜ) ↦ w j.val)
      (fun j ↦ v.val j.val) = QuadraticMap.weightedSumSquares R w v.val
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    rw [← Finset.sum_subtype ({i₀} : Finset I)ᶜ (fun _ ↦ Iff.rfl)
      (fun i ↦ w i * (v.val i * v.val i))]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hi' : i = i₀ := by simpa using hi
    subst i
    simp [show v.val i₀ = 0 from v.property]

/-- The complementary coordinates carry precisely their induced order. -/
def coordinateHyperplaneOrder [LinearOrder I] (i₀ : I) :
    Fin (({i₀} : Finset I)ᶜ).card ≃o ↥(({i₀} : Finset I)ᶜ) :=
  Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard rfl)

theorem coordinateHyperplane_card (i₀ : I) :
    (({i₀} : Finset I)ᶜ).card = Fintype.card I - 1 := by simp [Finset.card_compl]

end ClassicalFPP
