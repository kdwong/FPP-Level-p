import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpinLift
import AlgebraicFPP.PlaneSignedTorus
import AlgebraicFPP.PlaneCircleTorus
import AlgebraicFPP.PlaneSimultaneous
import AlgebraicFPP.PlaneRealRows
import AlgebraicFPP.PlanePrefixDirection
import ClassicalFPP.SectionSevenSpinTorus

/-! Choice of orientation for the simultaneous lift. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 310000
set_option maxRecDepth 3000

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ D, deriv c D = F.L (P.inclusion D))

variable {n : ℕ} (b : Fin n ↪ Fin r)
local notation "U₁" => (S.onList b).pair
variable {m : ℕ} {D : CompactWeightData P}
    {e : Basis (Fin r ⊕ Fin m) ℂ D.h}

include W hd in
theorem signed_lift (K : ABPTV.CompactRealization A) (T : SpinTorus D e)
    (hr : ∀ E i j, deriv c ((CoordinateConjugation.complexification A).tangent E) i j =
      conj (deriv c E i j))
    (fit : r ≤ m)
    {θ : ℂ} (hθ : θ * θ = -1)
    (hrot : ∀ i, F.L (D.h.incl (pairedPlane fit e i)).val = θ • R.circle i) :
    (U₁).Simultaneous c := by
  have he : θ = Complex.I ∨ θ = -Complex.I := by
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    rw [sq,sq,hθ,Complex.I_mul_I]
  rcases he with rfl|rfl
  · exact W.spin_lift S c hd b K T hr fit hrot
  refine W.spin_lift S c hd b K (T.reorient (fun _ ↦ true)) hr fit ?_
  intro i
  have he : pairedPlane fit (SpinTorus.orientedBasis (fun _ ↦ true) e) i =
      -pairedPlane fit e i := by simp [pairedPlane,SpinTorus.orientedBasis_apply,add_comm]
  rw [he,map_neg]
  change F.L (-_) = _
  rw [map_neg,hrot,neg_smul,neg_neg]

#print axioms signed_lift
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
