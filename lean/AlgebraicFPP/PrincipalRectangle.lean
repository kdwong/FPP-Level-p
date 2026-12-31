import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalLineAxes
import AlgebraicFPP.SignatureSplitElement

/-! The Killing form on the rectangular tensor basis. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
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
    {c d : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes c d

local notation "B₀" => pairedBasis (c+d) c
local notation "m₀" => signatureComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

theorem rectangle_perp (i l : Fin (c+d)) (j k : Fin c) (h : (i,j) ≠ (l,k)) :
    κ ((J₀) ((B₀) (i,j))).val ((J₀) ((B₀) (l,k))).val = 0 := by
  have h₁ := signatureFrame_entry P hθ f i j
  have h₂ := signatureFrame_entry P hθ f l k
  have hd := orthogonalSignatureMatrix_diagonal (Fin ε) (Fin a) (Fin δ) (Fin b)
  have ne (u : Fin (c+d)) (v : Fin c) : f.axis (.inl u) ≠ f.axis (.inr v) :=
    fun eq ↦ by cases f.axis.injective eq
  by_cases hi : i = l
  · have hj : j ≠ k := fun hj ↦ h (Prod.ext hi hj)
    have he : f.axis (.inr j) ≠ f.axis (.inr k) :=
      fun q ↦ hj (Sum.inr.inj (f.axis.injective q))
    exact PairedLines.perpendicular (m₀) hd (ne i j).symm (ne l j).symm he (h₁.trans (add_comm _ _)) h₂
  exact PairedLines.perpendicular (m₀) hd (ne i j)
    (fun q ↦ hi (Sum.inl.inj (f.axis.injective q))) (ne i k) h₁ h₂

#print axioms rectangle_perp
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
