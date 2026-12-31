import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCoefficientGrade
import AlgebraicFPP.PlaneMixedAxes
import AlgebraicFPP.PlaneCompactCartan
import AlgebraicFPP.OrthogonalHalfTurn
import AlgebraicFPP.OrthogonalEvenInner
import AlgebraicFPP.PlaneStationaryInduction

/-! The simultaneous plane rotations, split axes and spin torus in the prescribed signature. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ClassicalFPP.SectionSeven
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P}
  {J : Type} [Fintype J] [DecidableEq J]

structure MixedFrame (fit : r ≤ b) (e : Basis (Fin r ⊕ Fin b) ℂ D.h)
    (o : PlaneSigns r b 0 1) (R : PairedLines (Fin r × Bool) J) (Θ : Matrix J J ℂ) where
  F : SplitMatrices P r J
  n : ℂ
  W : OrthogonalPlanes F R Θ
  nz : ∀ i, F.axis i ≠ 0
  perp : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0
  norm : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n
  realLie : ∀ X i j, F.L (complexificationConjugation g X) i j = conj (F.L X i j)
  turns : ∀ i, F.L (D.h.incl (pairedPlane fit (signedAxes e o) i)).val = Complex.I • R.circle i
  columns : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ)
  tangent : ∀ t, PlaneRotation.deriv columns t = F.L (P.inclusion t)
  realColumns : ∀ E i j, PlaneRotation.deriv columns
     ((CoordinateConjugation.complexification A).tangent E) i j =
       conj (PlaneRotation.deriv columns E i j)
  signs : R.Signed Θ 1

section
variable (fit : r ≤ b) (o : PlaneSigns r b 0 1)
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
  (hp : HasSignatureAction P)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1)
  (hr : P.AdjointDefinedOverReal)

local notation "e₀" => Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin 0)
  (Fin r) (Fin 1) (Fin b) P D hθ hD)
local notation "Q₀" => orthogonalSignatureMatrix (Fin 0) (Fin r) (Fin 1) (Fin b)
include hp hc hr in
theorem mixed_frame :
    ∃ U : MixedFrame fit (e₀) o (pairedRows fit o) (Q₀),
      U.F.L = signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b) := by
  obtain ⟨F,n,hL,W,hz,ha,hn⟩ := mixed_axes fit o P hθ hp hc
  obtain ⟨d,hd,hrd⟩ := mixed_columns P hp F hL hr
  obtain ⟨S⟩ := W.signed
  refine ⟨⟨F,n,W,hz,ha,hn,?_,?_,d,hd,hrd,S⟩,hL⟩
  · rw [hL]
    exact fun X i j ↦ signature_real_lie X i j
  · rw [hL]
    exact paired_matrix fit o P hθ D hD

#print axioms mixed_frame
end
end ClassicalFPP.SectionSeven
