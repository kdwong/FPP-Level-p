import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpreadMatrix
import AlgebraicFPP.PlanePositiveFrame
import AlgebraicFPP.PlanePairedRotation
import AlgebraicFPP.PlaneColumnMatrix

/-! The integral torus of simultaneous rotations and conjugation of its Lie algebra. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {n r : ℕ}
    {Q : Matrix J J ℂ}

namespace PairedLines
open RationalComodule PlaneRotation ABPTV SectionSeven.Axes
variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (J → ℂ))
    {R : PairedLines (Fin r × Bool) J} (S : Signed R Q 1) (b : Fin n ↪ Fin r)
local notation "A₁" => ℂ ⊗[ℝ] A₀
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ (A₁)
local notation "ι" => Fin n × Bool
local notation "P₁" => (S.onList b).pair

theorem Signed.circle_spread (i : Fin n) :
    (P₁).spread (Complex.I • skewUnit (i,true) (i,false)) = Complex.I • R.circle (b i) := by
  have hx : (Complex.I • skewUnit (i,true) (i,false))ᵀ =
      -(Complex.I • skewUnit (i,true) (i,false)) := by rw [transpose_smul,skewUnit_transpose,smul_neg]
  rw [← S.gl_circle b,←map_smul] <;> exact ((P₁).skew _ hx).symm

open SectionSeven
theorem Signed.paired_torus {I : Type} [Fintype I] [DecidableEq I]
    (p q : Fin r → I)
    (s : (A₁) →ₐc[ℂ] DiagonalLaurentCoordinate I)
    (h : ∀ i, (halfTurn (p i)).comp s.toAlgHom = (halfTurn (q i)).comp s.toAlgHom)
    (D : I → 𝔞)
    (ht : ∀ i, coordinateTangentMap s (diagonalLaurentTangent i) = (2:ℂ) • D i)
    (hd : ∀ i, deriv c (D (p i) + D (q i)) = Complex.I • R.circle i) :
    ∃ t : (A₁) →ₐc[ℂ] DiagonalLaurentCoordinate (Fin n),
      ∀ i, deriv c (coordinateTangentMap t (diagonalLaurentTangent i)) =
        (P₁).spread (Complex.I • skewUnit (i,true) (i,false)) := by
  obtain ⟨t,he⟩ := paired_rotation (p ∘ b) (q ∘ b) s (fun i ↦ h (b i)) D ht
  refine ⟨t,fun i ↦ ?_⟩
  rw [he,Function.comp_apply,Function.comp_apply,hd,S.circle_spread]

#print axioms Signed.paired_torus
end PairedLines
end ClassicalFPP.OrdinaryGrading
