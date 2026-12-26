import ClassicalFPP.SectionFourSymplecticWeylSpectrum

/-! The coordinate Hermitian form is invariant under every type-C root reflection. -/

noncomputable section

open Module
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I V N J : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N] [Finite J]

/-- The real part of the standard coordinate Hermitian form. -/
def symplecticCoordinateHermitianForm (e : Basis I ℂ V) (x y : V) : ℝ :=
  (∑ i, conj (e.repr x i) * e.repr y i).re

theorem symplecticCoordinateHermitianForm_signedBasis
    (e : Basis I ℂ V) (b : I → Bool) (x y : V) :
    symplecticCoordinateHermitianForm (signedSymplecticWeightBasis e b) x y =
      symplecticCoordinateHermitianForm e x y := by
  unfold symplecticCoordinateHermitianForm
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro i _
  cases hb : b i <;>
    simp [signedSymplecticWeightBasis, Basis.repr_unitsSMul, hb]

variable (P : RootPairing J ℂ V N) [P.IsRootSystem]
  (e : Basis I ℂ V) (he : Set.range P.root = symplecticCoordinateRoots e)

include he

private theorem coordinateHermitian_difference (α : J) (i j : I) (hij : i ≠ j)
    (hα : P.root α = e i - e j) (x y : V) :
    symplecticCoordinateHermitianForm e (P.reflection α x) (P.reflection α y) =
      symplecticCoordinateHermitianForm e x y := by
  unfold symplecticCoordinateHermitianForm
  simp_rw [reflection_difference_coordinates P e he α i j hij hα]
  exact congrArg Complex.re
    (Equiv.sum_comp (Equiv.swap i j)
      (fun k ↦ conj (e.repr x k) * e.repr y k))

private theorem coordinateHermitian_long (α : J) (i : I)
    (hα : P.root α = 2 • e i) (x y : V) :
    symplecticCoordinateHermitianForm e (P.reflection α x) (P.reflection α y) =
      symplecticCoordinateHermitianForm e x y := by
  unfold symplecticCoordinateHermitianForm
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro k _
  rw [reflection_long_coordinates P e he α i hα x k,
    reflection_long_coordinates P e he α i hα y k]
  split_ifs <;> simp

private theorem coordinateHermitian_signed_difference (α : J) (b : I → Bool)
    (i j : I) (hij : i ≠ j)
    (hα : P.root α = signedSymplecticWeightBasis e b i -
      signedSymplecticWeightBasis e b j) (x y : V) :
    symplecticCoordinateHermitianForm e (P.reflection α x) (P.reflection α y) =
      symplecticCoordinateHermitianForm e x y := by
  rw [← symplecticCoordinateHermitianForm_signedBasis e b (P.reflection α x)
      (P.reflection α y),
    ← symplecticCoordinateHermitianForm_signedBasis e b x y]
  exact coordinateHermitian_difference P (signedSymplecticWeightBasis e b)
    (he.trans (symplecticCoordinateRoots_signedWeightBasis e b).symm)
    α i j hij hα x y

/-- Every reflection of a type-C root preserves the coordinate Hermitian form. -/
theorem symplecticCoordinateHermitianForm_reflection (α : J) (x y : V) :
    symplecticCoordinateHermitianForm e (P.reflection α x) (P.reflection α y) =
      symplecticCoordinateHermitianForm e x y := by
  obtain ⟨s, t, hst, hα⟩ := he ▸ Set.mem_range_self α
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      exact coordinateHermitian_difference P e he α i j
        (fun hij ↦ hst (congrArg Sum.inl hij)) hα x y
    | inr j =>
      by_cases hij : i = j
      · subst j
        apply coordinateHermitian_long P e he α i ?_ x y
        simpa [signedCoordinateVector, two_smul] using hα
      · apply coordinateHermitian_signed_difference P e he α
          (fun k ↦ decide (k = j)) i j hij ?_ x y
        simpa [signedSymplecticWeightBasis_apply, hij, signedCoordinateVector] using hα
  | inr i =>
    cases t with
    | inl j =>
      by_cases hij : i = j
      · subst j
        let b : I → Bool := fun k ↦ decide (k = i)
        rw [← symplecticCoordinateHermitianForm_signedBasis e b (P.reflection α x)
            (P.reflection α y),
          ← symplecticCoordinateHermitianForm_signedBasis e b x y]
        apply coordinateHermitian_long P (signedSymplecticWeightBasis e b)
          (he.trans (symplecticCoordinateRoots_signedWeightBasis e b).symm)
          α i ?_ x y
        simpa [b, signedSymplecticWeightBasis_apply, signedCoordinateVector,
          two_smul, sub_eq_add_neg] using hα
      · apply coordinateHermitian_signed_difference P e he α
          (fun k ↦ decide (k = i)) i j hij ?_ x y
        simpa [signedSymplecticWeightBasis_apply, hij, Ne.symm hij,
          signedCoordinateVector] using hα
    | inr j =>
      apply coordinateHermitian_difference P e he α j i
        (fun hji ↦ hst (congrArg Sum.inr hji.symm)) ?_ x y
      simpa [signedCoordinateVector, sub_eq_add_neg, add_comm] using hα

end ClassicalFPP.SectionFour
