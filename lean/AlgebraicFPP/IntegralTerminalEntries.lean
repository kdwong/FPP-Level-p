import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalFrame
import AlgebraicFPP.IntegralFlagRowConjugacy
import AlgebraicFPP.IntegralFlagRowRotations

/-! The corrected involution in the two orthogonal rows of Section 6. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)

open TauCeti.Comodule PlaneRotation CompactFactor
variable {P f} (d : Actions P f)

open BlockAxes
local notation "E" => Fin (R.c + R.d) ⊕ Fin R.c
local notation "T" => complexificationLieEquiv P.theta

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] ρP [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] in
include hθ in
private theorem frame_theta (X : G) (i j : E) :
    L ((T) X) (f.axis i) (f.axis j) =
      (if side i = side j then 1 else -1) * L X (f.axis i) (f.axis j) := by
  let c := orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
  have h (u : Idx) : c u = side u := by cases u <;> rfl
  let Φ := signatureComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  have he : L ((T) X) = matrixTheta c (L X) := by
    change (Φ ((T) X)).val = matrixTheta c (Φ X).val
    dsimp only [Φ,c]
    rw [hθ,signatureComplexificationEquiv_cartan,orthogonalSignatureCartan_val,
      orthogonalSignatureMatrix_conjugation]
  rw [he]
  change rowSign (c (f.axis i)) * rowSign (c (f.axis j)) * _ = _
  simp only [h,← f.side_eq i j]
  cases side (f.axis i) <;> cases side (f.axis j) <;> simp [rowSign]

include hθ in
theorem Actions.correction_entries (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (s : Fin (R.c+R.d) → ℂ)
    (hx : ∀ i, atPoint k.ofConv d.large (R.extendedBasis i) = (-s i) • R.extendedBasis i)
    (hy : pointRepresentation d.small k = 1)
    (X : G) (i j : E) :
    L (correction (P := P) k X) (f.axis i) (f.axis j) * Sum.elim s (fun _ ↦ (1:ℂ)) j =
      Sum.elim s (fun _ ↦ (1:ℂ)) i * L X (f.axis i) (f.axis j) := by
  have hy' (i : Fin R.c) : atPoint k.ofConv d.small (R.initialBasis i) =
      (1:ℂ) • R.initialBasis i := by
    change pointRepresentation d.small k (R.initialBasis i) = _
    rw [hy,one_smul]; rfl
  have hw := d.conjugacy hθ hp hc k.ofConv (fun i ↦ -s i) (fun _ ↦ 1) hx hy' ((T) X) i j
  rw [frame_theta hθ] at hw
  rw [correction_apply]
  rcases i with i|i <;> rcases j with j|j <;> simpa [side] using hw

#print axioms Actions.correction_entries
end RowRotation
end ClassicalFPP.OrdinaryGrading
