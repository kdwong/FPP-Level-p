import ClassicalFPP.SectionFiveCompactPrefix

/-! Prefix Cartan elements are sums of their coordinate Cartan elements. -/

noncomputable section
open LieAlgebra
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

theorem minusculePrefixElement_sum_coordinates (r j : ℕ) :
    (∑ i : Fin r, if i.val < j then minusculeDiagonal (Pi.single i 1) else 0) =
      minusculePrefixElement r j := by
  classical
  apply minusculeCartanEquiv.injective
  ext k
  change minusculeCartanCoordinate k _ = minusculeCartanCoordinate k _
  simp only [map_sum, apply_ite, map_zero, minusculeCartanCoordinate_diagonal,
    minusculePrefixElement]
  rw [Finset.sum_eq_single k]
  · simp [Pi.single_apply]
  · intro i _ hik
    simp [Pi.single_apply, hik, hik.symm]
  · simp

theorem minusculePrefixElement_sum_front_coordinates (s m j : ℕ) (hj : j ≤ s) :
    (∑ i : Fin s, if i.val < j then minusculeDiagonal (Pi.single (i.castAdd m) 1) else 0) =
      minusculePrefixElement (s + m) j := by
  classical
  apply minusculeCartanEquiv.injective
  ext k
  change minusculeCartanCoordinate k _ = minusculeCartanCoordinate k _
  simp only [map_sum, apply_ite, map_zero, minusculeCartanCoordinate_diagonal,
    minusculePrefixElement]
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k
  · rw [Finset.sum_eq_single k]
    · simp [Pi.single_apply]
    · intro i _ hik
      simp [Pi.single_apply, hik, hik.symm]
    · simp
  · have hneq (i : Fin s) : i.castAdd m ≠ k.natAdd s := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have htail : ¬ (k.natAdd s).val < j := by simp only [Fin.val_natAdd]; omega
    simp [Pi.single_apply, hneq, htail]
    omega

end ClassicalFPP.SectionFive
