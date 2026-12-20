import ClassicalFPP.SectionFourCharacterTwistForms
import ClassicalFPP.RationalTrace
import ClassicalFPP.DeterminantDifferential
import ClassicalFPP.HermitianDeterminant

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}

/-- The differential of every integral nonnegative power of a character. -/
theorem tangentFunctional_groupLike_pow (c : GroupLike ℂ B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (n : ℕ) :
    tangentFunctional B D ((c : B) ^ n) = (n : ℂ) * tangentFunctional B D (c : B) := by
  have hc := c.isGroupLikeElem_val.counit_eq_one
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    have h := tangentFunctional_mul (B := B) D 1 1
    have he : Coalgebra.counit (R := ℂ) (1 : B) = 1 := map_one (Bialgebra.counitAlgHom ℂ B)
    simp only [one_mul, he, mul_one] at h
    have e := congrArg (fun z : ℂ ↦ z - tangentFunctional B D 1) h
    simpa only [sub_self, add_sub_cancel_left] using e.symm
  | succ n ih =>
    rw [pow_succ, tangentFunctional_mul, ih, hc,
      ← Bialgebra.counitAlgHom_apply, map_pow]
    simp only [Bialgebra.counitAlgHom_apply, hc, one_pow, mul_one, one_mul, Nat.cast_succ]
    rw [add_mul, one_mul]

variable (E : PairModule.{u} P) [FiniteDimensional ℂ E.V]

/-- The determinant coefficient of the actual finite-dimensional pair module. -/
def pairDeterminantCoefficient : B :=
  letI := E.coaction
  Matrix.det (coefficientMatrix (C := B) (Module.finBasis ℂ E.V))

private theorem pairDeterminantCoefficient_groupLike :
    IsGroupLikeElem ℂ (pairDeterminantCoefficient E) := by
  letI := E.coaction
  exact isGroupLikeElem_det_coefficientMatrix (Module.finBasis ℂ E.V)

private theorem pairAction_trace_rational (x : g) :
    ((LinearMap.trace ℂ E.V).comp E.action.toLinearMap).rTensor B (P.adjoint.coact x) =
      LinearMap.trace ℂ E.V (E.action x) ⊗ₜ[ℂ] (1 : B) := by
  letI := P.adjoint
  letI := E.coaction
  letI := tensor ℂ B g E.V
  obtain ⟨F, hF⟩ := E.covariance
  apply trace_rational E.action.toLinearMap
  intro y v
  have h := F.map_coact_apply (y ⊗ₜ[ℂ] v)
  have he : F (y ⊗ₜ[ℂ] v) = E.action y v := by
    change F.toLinearMap (y ⊗ₜ[ℂ] v) = _
    rw [hF, TensorProduct.lift.tmul]
    rfl
  rw [hF, tensor_coact, tensorCoact_tmul, he] at h
  exact h.symm

/-- The determinant power is constructed from the original coaction and
its infinitesimal trace, rather than from a specified weight shift alone. -/
def pairDeterminantCharacter (n : ℕ) : PairCharacter P where
  value := ⟨pairDeterminantCoefficient E ^ n, (pairDeterminantCoefficient_groupLike E).pow⟩
  differential :=
    { toLinearMap := (n : ℂ) • ((LinearMap.trace ℂ E.V).comp E.action.toLinearMap)
      map_lie' := by
        intro x y
        change (n : ℂ) * LinearMap.trace ℂ E.V (E.action ⁅x, y⁆) = ⁅_, _⁆
        rw [E.action.map_lie, LinearMap.trace_lie, mul_zero, Ring.lie_def, mul_comm, sub_self] }
  adjoint := by
    intro x
    change ((n : ℂ) • ((LinearMap.trace ℂ E.V).comp E.action.toLinearMap)).rTensor B
      (P.adjoint.coact x) = ((n : ℂ) * LinearMap.trace ℂ E.V (E.action x)) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, pairAction_trace_rational]
    exact TensorProduct.smul_tmul' _ _ _
  tangent := by
    intro D
    letI := E.coaction
    change (n : ℂ) * LinearMap.trace ℂ E.V (E.action (P.inclusion D)) =
      tangentFunctional B D (pairDeterminantCoefficient E ^ n)
    rw [tangentFunctional_groupLike_pow ⟨_, pairDeterminantCoefficient_groupLike E⟩]
    unfold pairDeterminantCoefficient
    rw [tangent_det_coefficientMatrix, ← E.differential D]

/-- Every determinant power of a Hermitian finite-dimensional pair module
is unitary for the original pair conjugation. The form may be indefinite. -/
theorem pairDeterminantCharacter_unitary (γ : PairConjugation P)
    (H : E.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate) (n : ℕ) :
    (pairDeterminantCharacter E n).IsUnitary γ := by
  constructor
  · intro x
    have h := trace_eq_conj_of_adjoint H.toForm hH.1 (E.action x)
      (-E.action (γ.lie x)) (H.lieInvariant x)
    rw [map_neg] at h
    have ht : LinearMap.trace ℂ E.V (E.action (γ.lie x)) =
        -conj (LinearMap.trace ℂ E.V (E.action x)) := neg_eq_iff_eq_neg.mp h
    change (n : ℂ) * LinearMap.trace ℂ E.V (E.action (γ.lie x)) =
      -conj ((n : ℂ) * LinearMap.trace ℂ E.V (E.action x))
    rw [ht, map_mul, map_natCast, mul_neg]
  · intro p
    have h := det_atPoint_conjugate_mul E.coaction γ.coordinate H.toForm hH.1 H.compactInvariant p
    rw [det_atPoint, det_atPoint] at h
    change conj ((γ.coordinate.point p).ofConv (pairDeterminantCoefficient E)) *
      p.ofConv (pairDeterminantCoefficient E) = 1 at h
    change conj ((γ.coordinate.point p).ofConv (pairDeterminantCoefficient E ^ n)) *
      p.ofConv (pairDeterminantCoefficient E ^ n) = 1
    rw [map_pow, map_pow, map_pow, ← mul_pow]
    change (conj ((γ.coordinate.point p).ofConv (pairDeterminantCoefficient E)) *
      p.ofConv (pairDeterminantCoefficient E)) ^ n = 1
    rw [h, one_pow]

end ClassicalFPP.SectionFour
