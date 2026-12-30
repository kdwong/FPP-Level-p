import AlgebraicFPP.CompactHighestTransport
import AlgebraicFPP.CompactNormTransport
import AlgebraicFPP.PositiveCompactConjugacy
import AlgebraicFPP.HCFirstLevel

/-! The first noncompact level is independent of the choice of a positive
compact Cartan and of the positive scale of the Killing form. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g} {D E : CompactWeightData P}

namespace CompactWeightData

/-- All lowest types, including all minimizers of the same norm, correspond. -/
theorem lowest_iff (hP : P.CompactOrbits) (hD : D.HasKillingNorm) (hE : E.HasKillingNorm)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : RationalRepresentation K V)
    (τ : CompactType K) : D.IsLowest c τ ↔ E.IsLowest c τ := by
  obtain ⟨k,C,he,hc⟩ := conjugacy hP hD hE
  have hw := highest_iff (D := D) (E := E) C he hc
  have ho := cost_order (D := D) (E := E) C hc he hP hD hE
  have eq (ν : Module.Dual ℂ E.h) : C.push (C.symm.push ν) = ν := C.symm.push_symm ν
  constructor
  · rintro ⟨hτ,μ,hμ,h⟩
    refine ⟨hτ,C.push μ,(hw _ _).mp hμ,fun ξ ν hξ hν ↦ ?_⟩
    have h' := h ξ (C.symm.push ν) hξ ((hw _ _).mpr (by rwa [eq]))
    exact (ho μ (C.symm.push ν)).mpr h' |>.trans_eq (congrArg E.cost (eq ν))
  · rintro ⟨hτ,μ,hμ,h⟩
    refine ⟨hτ,C.symm.push μ,(hw _ _).mpr (by rwa [eq]),fun ξ ν hξ hν ↦ ?_⟩
    apply (ho _ _).mp
    rw [eq]
    exact h ξ _ hξ ((hw _ _).mp hν)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem neighbor_independent (D E : CompactWeightData P) (τ ξ : CompactType K) :
    D.IsNeighbor τ ξ ↔ E.IsNeighbor τ ξ := by
  letI := P.adjoint
  have h : D.noncompact = E.noncompact := by
    ext x
    change x ∈ D.noncompact.toSubmodule ↔ x ∈ E.noncompact.toSubmodule
    rw [D.noncompact_carrier,E.noncompact_carrier]
  unfold IsNeighbor
  rw [h]

end CompactWeightData

/-- The entire subspaces coincide, with no choice of multiplicity spaces. -/
theorem ABPTV.firstLevel_independent (hP : P.CompactOrbits)
    (hD : D.HasKillingNorm) (hE : E.HasKillingNorm)
    (R : P.pairCoordinates.Presentation) (X : HC.{0} R.pair) :
    ABPTV.firstLevel R D X = ABPTV.firstLevel R E X := by
  have ht (τ : CompactType K) :
      D.IsLowestJoint R X.obj.toJointRepresentation τ ↔ E.IsLowestJoint R X.obj.toJointRepresentation τ := by
    let Y := ABPTV.inCoordinates (P := P.pairCoordinates) R X
    exact (D.lowest_joint_iff (R := R) Y τ).trans
      ((CompactWeightData.lowest_iff hP hD hE Y.coaction τ).trans
        (E.lowest_joint_iff (R := R) Y τ).symm)
  simp only [ABPTV.firstLevel,ht,ABPTV.neighbor_iff,CompactWeightData.neighbor_independent D E]

end ClassicalFPP
