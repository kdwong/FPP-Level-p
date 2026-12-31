import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingSum
import AlgebraicFPP.SignaturePlaneAction
import AlgebraicFPP.SignatureIdeal

/-! Real orthogonal lines paired in blocks in either order of the signature. -/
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

namespace OrthogonalAxes
variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {n c r : ℕ} {T : Type}
  (f : RealFrame (CompactRowIndex E I) (CompactRowIndex F K) n c)
  (u : (Fin r × T) ↪ Fin n) (v : (Fin r × T) ↪ Fin c)
local notation "Idx" => OrthogonalCompactIndex E I F K
local notation "φ" => signatureComplexificationEquiv E I F K
local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K
local notation "κ" => killingForm ℂ (G)
local notation "L" => signatureMatrices E I F K
local notation "col" => orthogonalRowColor E I F K

def lines : PairedLines (Fin r × T) (Idx) where
  u := ⟨fun i ↦ f.axis (.inl (u i)), fun _ _ h ↦ u.injective (Sum.inl.inj (f.axis.injective h))⟩
  v := ⟨fun i ↦ f.axis (.inr (v i)), fun _ _ h ↦ v.injective (Sum.inr.inj (f.axis.injective h))⟩
  disjoint := fun _ _ h ↦ by cases f.axis.injective h

def element (i : Fin r × T) : G :=
  (signatureRealTensor P hθ f.rectangle (pairedBasis n c (u i,v i))).val

local notation "X" => element P hθ f u v
local notation "q" => lines f u v

theorem matrix (i : Fin r × T) : (L) ((X) i) = (q).axis i :=
  signatureFrame_entry P hθ f (u i) (v i)

theorem lengths [Fintype T] :
    (∀ i j : Fin r, i ≠ j → κ (∑ a, (X) (i,a)) (∑ b, (X) (j,b)) = 0) ∧
    ∃ z : ℂ, ∀ i : Fin r, κ (∑ a, (X) (i,a)) (∑ b, (X) (i,b)) = z := by
  refine (q).killing_blocks (φ) (orthogonalSignatureMatrix_diagonal E I F K)
    ?_ ?_ (X) (matrix P hθ f u v)
  · intro i j
    cases f <;> rfl
  · intro i j
    cases f <;> rfl

#print axioms lengths
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
