import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalLineAxes
import AlgebraicFPP.PlaneSignatureColumns
import AlgebraicFPP.PlaneAdjointColumn
import AlgebraicFPP.PlaneColumnOrthogonal

/-! The complex compact points preserve the two real rows and the
quadratic form in the orthonormal basis. -/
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


open Langlands.LinearAlgebraicGroups PlaneRotation WithConv
open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
    (c₀ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (I → ℂ))
    (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)

include hs hc in
theorem array_block [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
    (b : I → Bool) (hd : ∀ D i j, b i ≠ b j → deriv c₀ D i j = 0)
    (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) :
    ∀ i j, b i ≠ b j → array c₀ k i j = 0 := by
  let q : I → ℂ := fun i ↦ if b i then 1 else 0
  have ht (D) : deriv c₀ D * diagonal q = diagonal q * deriv c₀ D := by
    ext i j
    rw [mul_diagonal,Matrix.diagonal_mul]
    by_cases h : b i = b j
    · rw [show q i = q j by simp [q,h],mul_comm]
    rw [hd D i j h,zero_mul,mul_zero]
  have hh := intertwine c₀ hs hc c₀ (diagonal q) ht k
  intro i j hij
  have he := congrArg (fun X : Matrix I I ℂ ↦ X i j) hh
  simp only [mul_diagonal,Matrix.diagonal_mul,q] at he
  cases h₁ : b i <;> cases h₂ : b j <;>
    simp [h₁,h₂] at hij he <;> first | exact he | exact he.symm

local notation "col" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

include hθ hc in
theorem signature_array (hp : HasSignatureAction P) (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) :
    ∃ S : Matrix (Idx) (Idx) ℂ, Sᵀ * S = 1 ∧
      (∀ i j, (col) i ≠ (col) j → S i j = 0) ∧
      ∀ X, (L) (atPoint k P.adjoint X) * S = S * (L) X := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨a,ha⟩ := signature_columns P hp
  refine ⟨array a (toConv k),PlaneRotation.orthogonal a R.separates hc ?_ _,
    array_block a R.separates hc (col) ?_ _,PlaneRotation.adjoint R hc a (L) ha _⟩
  · intro D
    rw [ha]
    exact (signatureRealCompactMatrix_properties P hθ D).1
  intro D
  rw [ha]
  exact (signatureRealCompactMatrix_properties P hθ D).2

#print axioms signature_array
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
