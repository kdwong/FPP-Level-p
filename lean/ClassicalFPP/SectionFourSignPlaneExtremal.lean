import ClassicalFPP.SectionFourPlaneDiscreteSeriesOrthogonalSum
import ClassicalFPP.SectionFourCentralOrdinaryPlanePair

/-! The extremal circle lines in a discrete plane used in Proposition 4.5. -/

noncomputable section

namespace ClassicalFPP.SectionFour.RealPlane

/-- A vector of a specified Cartan weight in the discrete plane is its
coefficient on the unique basis vector of that weight times that vector. -/
theorem planeDiscrete_weight_vector_eq_smul {k : ℕ} (hk : 0 < k)
    (s : Bool) (m : ℕ) (v : planeDiscreteCarrier)
    (hv : planeDiscreteH k v = planeDiscreteWeight k s m • v) :
    v = v (s, m) • planeDiscreteBasis s m := by
  classical
  ext i
  by_cases hi : i = (s, m)
  · subst i
    simp [planeDiscreteBasis]
  · obtain ⟨t, l⟩ := i
    have he := congrArg (fun w : planeDiscreteCarrier ↦ w (t, l)) hv
    rw [planeDiscreteH_apply] at he
    change planeDiscreteWeight k t l * v (t, l) = planeDiscreteWeight k s m * v (t, l) at he
    have hne : planeDiscreteWeight k t l ≠ planeDiscreteWeight k s m :=
      fun h ↦ hi (planeDiscreteWeight_injective k hk h)
    have hz : v (t, l) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
      rw [sub_mul, he, sub_self]
    simp [planeDiscreteBasis, hi, hz]

/-- In the range of circle degrees of the two exterior powers, a
nonzero weight vector of the discrete plane of lowest degree two belongs
to one of its two extremal lines. -/
theorem planeDiscrete_degree_two_eigenvector {d : ℤ} (hd : |d| ≤ 2)
    {v : planeDiscreteCarrier} (hv : planeDiscreteH 2 v = (d : ℂ) • v) (hne : v ≠ 0) :
    (d = 2 ∧ v = v (true, 0) • planeDiscreteBasis true 0) ∨
      (d = -2 ∧ v = v (false, 0) • planeDiscreteBasis false 0) := by
  rcases eq_or_ne d 2 with rfl | hp
  · refine Or.inl ⟨rfl, planeDiscrete_weight_vector_eq_smul (k := 2) (by decide) true 0 v ?_⟩
    norm_num [planeDiscreteWeight] at hv ⊢
    exact hv
  rcases eq_or_ne d (-2) with rfl | hm
  · refine Or.inr ⟨rfl, planeDiscrete_weight_vector_eq_smul (k := 2) (by decide) false 0 v ?_⟩
    norm_num [planeDiscreteWeight] at hv ⊢
    exact hv
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  exact (hne (planeDiscrete_no_middle_weight 2 d (by omega) (by omega) v hv)).elim

end ClassicalFPP.SectionFour.RealPlane

namespace ClassicalFPP.SectionFour

open LieAlgebra Langlands.RealCoveringGroups RealPlane
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The degree-two extremal line assertion for the prescribed ordinary
Levi plane, for a Lie algebra element projecting to its circle generator. -/
theorem centralOrdinaryDiscretePlane_degree_two_eigenvector
    {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (q : Fin (n - s)) (hq : q.val < s) (X : centralOrdinaryFiberLieAlgebras s hs)
    (hX : centralOrdinaryDerivedPlaneProjection s hs q hq X = planeH)
    {d : ℤ} (hd : |d| ≤ 2) {v : planeDiscreteCarrier} (hne : v ≠ 0)
    (hv : (centralOrdinaryDiscretePlaneModule s hs hpos μ hμ hlen hform q hq 2 (by decide)).lieAction
      X v = (d : ℂ) • v) :
    (d = 2 ∧ v = v (true, 0) • planeDiscreteBasis true 0) ∨
      (d = -2 ∧ v = v (false, 0) • planeDiscreteBasis false 0) := by
  change planeDiscreteLieAction 2 (centralOrdinaryDerivedPlaneProjection s hs q hq X) v =
    (d : ℂ) • v at hv
  rw [hX, planeDiscreteLieAction_H] at hv
  exact planeDiscrete_degree_two_eigenvector hd hv hne

end ClassicalFPP.SectionFour
