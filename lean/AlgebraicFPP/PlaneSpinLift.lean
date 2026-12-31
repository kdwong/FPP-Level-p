import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeviCoordinates
import AlgebraicFPP.PlaneCircleTorus
import AlgebraicFPP.PlaneSimultaneous
import AlgebraicFPP.PlaneRealRows
import AlgebraicFPP.PlanePrefixDirection
import ClassicalFPP.SectionSevenSpinTorus

/-! Lifting every simultaneous special orthogonal block to the compact group. -/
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

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
include hd in
theorem faithful : Function.Injective (deriv c) := by
  intro D E h
  rw [hd,hd] at h
  exact P.injective_inclusion (F.faithful h)

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
include W hd in
theorem skew (D) : (deriv c D)ᵀ = -deriv c D := by
  have he : P.inclusion.range = P.k := P.range_eq_fixed
  rw [hd,←W.compact,←he]
  exact ⟨D,rfl⟩

variable {n : ℕ} (b : Fin n ↪ Fin r)
local notation "ι" => Fin n × Bool
local notation "U₁" => (S.onList b).pair

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
include W hd in
theorem skew_lift (Y : Matrix (ι) (ι) ℂ) (hY : Yᵀ = -Y) :
    ∃ D, deriv c D = (U₁).spread Y := by
  obtain ⟨X,hX⟩ := (W.range _).mpr ((U₁).frame.member Y)
  have hx : X ∈ P.k := (W.compact _).mpr (by rw [hX];exact (U₁).compact Y hY)
  refine ⟨P.compactTangentEquiv ⟨X,hx⟩,?_⟩
  rw [hd,P.compactTangentEquiv_inclusion]
  exact hX.trans ((U₁).skew _ hY)

variable {m : ℕ} {D : CompactWeightData P}
    {e : Basis (Fin r ⊕ Fin m) ℂ D.h}

include W hd in
theorem spin_lift (K : ABPTV.CompactRealization A) (T : SpinTorus D e)
    (hr : ∀ E i j, deriv c ((CoordinateConjugation.complexification A).tangent E) i j =
      conj (deriv c E i j))
    (fit : r ≤ m)
    (hrot : ∀ i, F.L (D.h.incl (pairedPlane fit e i)).val = Complex.I • R.circle i) :
    (U₁).Simultaneous c := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (C)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have h (i : Fin r) : deriv c (P.compactTangentEquiv (D.h.incl (e (.inl i))) +
      P.compactTangentEquiv (D.h.incl (e (.inr (Fin.castLE fit i))))) =
      Complex.I • R.circle i := by
    rw [hd,←map_add,←map_add,P.compactTangentEquiv_inclusion]
    exact hrot i
  obtain ⟨s,ht⟩ := S.paired_torus c b Sum.inl (fun i ↦ Sum.inr (Fin.castLE fit i))
    T.restrict (fun i ↦ (T.full_rotation _).trans (T.full_rotation _).symm)
    (fun i ↦ P.compactTangentEquiv (D.h.incl (e i))) T.tangent h
  exact (U₁).simultaneous_lift c K (faithful c hd) (W.skew c hd)
    (W.skew_lift S c hd b) ((S.onList b).paired_real c hr) s ht

#print axioms spin_lift
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
