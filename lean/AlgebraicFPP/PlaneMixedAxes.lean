import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMixedMatrix
import AlgebraicFPP.PlaneSignatureColumns
import AlgebraicFPP.PlaneTangentCircles
import ClassicalFPP.SectionSixRealCompactCartan
import AlgebraicFPP.OrthogonalCompactReality
import AlgebraicFPP.PlaneSignatureReal
import AlgebraicFPP.PlanePrefixDirection

/-! The split matrices and compact action for the given signed mixed signature. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 740000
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
local notation "mat" => signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
variable [P.pairCoordinates.Presentation]
    [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))]
    (hp : HasSignatureAction P)
    (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1)
local notation "κ" => killingForm ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))
local notation "Q" => orthogonalSignatureMatrix (Fin 0) (Fin r) (Fin 1) (Fin b)

include hθ hp hc in
theorem mixed_axes :
    ∃ (F : SplitMatrices P r (J)) (n : ℂ), F.L = (mat) ∧
      OrthogonalPlanes F (pairedRows fit o) (Q) ∧
      (∀ i, F.axis i ≠ 0) ∧
      (∀ i j, i ≠ j → κ (F.axis i) (F.axis j) = 0) ∧
      ∀ i, κ (F.axis i) (F.axis i) = n := by
  obtain ⟨_,_,f,u,v,he⟩ := paired_frame fit o
  obtain ⟨F,n,hL,hh,_,hne,ho,hc'⟩ := signature_decomposition P hθ hp hc f u v
  exact ⟨F,n,hL,he ▸ signature_planes P hθ f u v hL hh,hne,ho,hc'⟩

open scoped ComplexConjugate
variable (F : SplitMatrices P r (OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)))
    (hL : F.L = signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b))

include hp hL in
theorem mixed_columns (hr : P.AdjointDefinedOverReal) :
    ∃ c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) ((J) → ℂ),
      (∀ t, PlaneRotation.deriv c t = F.L (P.inclusion t)) ∧
      ∀ E i j, PlaneRotation.deriv c ((CoordinateConjugation.complexification A).tangent E) i j =
       conj (PlaneRotation.deriv c E i j) := by
  obtain ⟨c,hd⟩ := signature_columns P hp
  rw [hL]
  exact ⟨c,hd,fun E i j ↦ by rw [hd,hd]; exact signature_real_tangent P hr E i j⟩

#print axioms mixed_axes
#print axioms mixed_columns
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
