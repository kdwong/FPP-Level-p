import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalCompactArray
import AlgebraicFPP.PrincipalPairSigns
import AlgebraicFPP.PrincipalCompactCovariance

/-! Covariance of the paired rotations at a regular split grading. -/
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


open RealFrame CompactFactor
variable (M : LineAxes P hθ f) (q : Grade c)
local notation "col" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "D₀" => signaturePlane P hθ f
local notation "H₀" => M.F.H q.val
local notation "E₀" p:arg => P.inclusion ((D₀) p)
local notation "J₁" p:arg => skewUnit (f.axis (planeStart p)) (f.axis (planeEnd p))

theorem stabilizer_signs (hp : HasSignatureAction P)
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)
    (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (hk : atPoint k P.adjoint (H₀) = H₀)
    {i j : Fin c} (h : i ≠ j) :
    ∃ z : ℂ, z*z = 1 ∧
      atPoint k P.adjoint (E₀ (leftPair (u₀) h)) = z • (E₀ (leftPair (u₀) h)) ∧
      atPoint k P.adjoint (E₀ (rightPair (c+d) h)) = z • (E₀ (rightPair (c+d) h)) := by
  obtain ⟨S,ho,hb,hS⟩ := signature_array P hθ hc hp k
  have hcol (i) : (col) i = RealFrame.side i := by cases i <;> rfl
  have hs : ∀ i j, RealFrame.side i ≠ RealFrame.side j → S i j = 0 :=
    fun i j hij ↦ hb i j (by rw [hcol,hcol];exact hij)
  have hfix (i : Fin c) : atPoint k P.adjoint (M.F.axis i) = M.F.axis i :=
    M.F.fixed (y := Pi.single i 1) k hk (fun u v he ↦
      congrArg (eigenvalue (Pi.single i 1)) (grade_injective q he))
  have ht (i : Fin c) : (L) (M.F.axis i) =
      symmetricUnit (f.axis (.inl ((u₀) i))) (f.axis (.inr i)) := by
    rw [M.axes]
    exact signatureFrame_entry P hθ f _ _
  obtain ⟨z,hz,h₁,h₂⟩ := f.paired_scales S ho hs (fun m ↦ by
    rw [← ht m]
    exact (congrArg (fun X ↦ (L) X * S) (hfix m).symm).trans (hS _)) h
  have he (p : SpinPlanes (c+d) c)
      (hr : S * (J₁ p) = (z • (J₁ p)) * S) :
      atPoint k P.adjoint (E₀ p) = z • (E₀ p) := by
    have hl : (L) (E₀ p) = (J₁ p) := signaturePlane_matrix P hθ f p
    apply M.F.faithful
    rw [M.matrix,map_smul]
    have hw := hS (E₀ p)
    rw [hl,hr] at hw
    rw [hl]
    simpa only [Matrix.mul_assoc,mul_eq_one_comm.mp ho,Matrix.mul_one] using
      congrArg (fun X ↦ X * Sᵀ) hw
  exact ⟨z,hz,he _ h₁,he _ h₂⟩

#print axioms stabilizer_signs
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
