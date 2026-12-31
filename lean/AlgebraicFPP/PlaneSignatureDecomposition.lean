import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureBlocks
import AlgebraicFPP.PlaneOrderedBlocks

/-! Split axes in the original signature, without any condition on the covering degree. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [R : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    {n c r : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) n c)
    (u : (Fin r × T) ↪ Fin n) (v : (Fin r × T) ↪ Fin c)
local notation "X₀" => element P hθ f u v

include hp hc in
theorem signature_decomposition :
    ∃ (D : SplitMatrices P r (Idx)) (z : ℂ), D.L = (L) ∧
      (∀ w, D.H w = ∑ i, (w i:ℂ) • ∑ t, (X₀) (i,t)) ∧
      (∀ i, D.axis i = ∑ t, (X₀) (i,t)) ∧ (∀ i, D.axis i ≠ 0) ∧
      (∀ i j, i ≠ j → κ (D.axis i) (D.axis j) = 0) ∧
      ∀ i, κ (D.axis i) (D.axis i) = z :=
  split_axes P hθ f u v (signature_conjugates P hp hc)

#print axioms signature_decomposition
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
