import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneShortCoordinates

/-! Visibility of a moving even coordinate in the prescribed signature. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "g" => SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "mat" => signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
local notation "d" => signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD
local notation "e" => Basis.ofEquivFun (d)



local notation "R" => CompactRowIndex (Fin 1) (Fin b)


open SectionSeven.LeadingTerm
local notation "S" => signedAxes (e) o
local notation "Q₀" => orthogonalSignatureMatrix (Fin 0) (Fin r) (Fin 1) (Fin b)

open SignedOrder
variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

include C in
theorem moving_root_visible (H : PlaneCoordinates D (e))
    (M : MixedFrame fit (e) o (pairedRows fit o) (Q₀))
    (hm : M.F.L = (mat)) (a : Grade r) (I : Finset (Fin r)) (i : Fin r) (hi : i ∈ I) :
    Visible D ((S).dualBasis (.inl i)) (M.F.direction a M.nz M.perp I) := by
  have hr : finrank ℂ D.h = finrank ℂ Q.C.h := by
    rw [signature_original_fullCartan_finrank (Fin 0) (Fin r) (Fin 1) (Fin b) P hθ D Q C hD,
      finrank_eq_card_basis (e)]
    simp
  let j := Fin.castLE fit i
  have hj : 0 < ((S).dualBasis (.inr j) D.positiveElement).re := by
    have hk : o.bottom.flip j ≠ true := fun h ↦ absurd (o.bottom.terminal j h).1 (by decide)
    rw [signedAxes_dual,PlaneSigns.apply]
    simpa [PlaneSigns.units,RowSigns.unit,hk] using H.chamber.positive (.inr j)
  have hZ : M.F.direction a M.nz M.perp I (M.F.axis i) = 2 := by
    let T := M.F.dualAxes a M.nz M.perp
    have he (k : Fin r) : T.coordinates (M.F.axis i) k = if k = i then 1 else 0 :=
      T.pairing k i
    change SplitMatrices.parameter 2 (slope I) (T.coordinates (M.F.axis i)) = 2
    simp [SplitMatrices.parameter,LinearMap.sum_apply,he,SignedOrder.slope,hi,mul_ite]
  obtain ⟨u,hu⟩ := lowering_turns o P hθ j
  refine visible_matrices C (S) (allPlanes o) (singleColumn r b) (free_column o)
    M.F.L M.F.faithful ?_ hr (.inl i) (.inr j) (by simp) hj M.realLie _
    (M.F.direction_real a M.nz M.perp I) (M.F.axis i) ?_ (by rw [hZ];exact two_ne_zero) u ?_
  · rw [hm]
    exact all_turns fit o P hθ D hD
  · exact (M.W.unit_matrix i).trans (paired_axis fit o i)
  · rw [hm]
    exact hu

#print axioms moving_root_visible
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
