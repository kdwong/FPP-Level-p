import AlgebraicFPP.Symplectic.AxesSignature
import ClassicalFPP.SectionFiveQuaternionicProductInverseConjugation
import ClassicalFPP.SectionFiveQuaternionicComplexPointEquiv
import ClassicalFPP.ProductPointEquivalence

/-! Matrix coordinates on the complex points of the quaternionic compact group. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
local notation "K[" a "," b "]" => quaternionicCompactProductCoordinateAlgebra a b
local notation "R[" a "," b "]" => ℂ ⊗[ℝ] (K[a,b])
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance
open WithConv RationalComodule Langlands.ClassicalAndExceptionalGroups
local notation "L[" a "]" => quaternionicCompactCoordinateAlgebra a
local notation "F[" a "," b "]" => quaternionicCompactProductMatrix a b
local notation "k[" a "," b "]" => quaternionicCompactProductPoints a b
local notation "T[" a "," b "]" => WithConv ((R[a,b]) →ₐ[ℂ] ℂ)
local notation "π[" a "," b "]" => productPointEquiv L[a] L[b]
local notation "O[" a "," b "]" => quaternionicCompactBlockCoordinates (Fin a) (Fin b)
local notation "δ[" a "," b "]" => CoordinateConjugation.complexification (K[a,b])

namespace CompactMatrices

/-- The matrix of the two compact symplectic factors acting on the
full space in the original order of the axes. -/
def matrix (a : T[p,q]) : M[p,q,ℂ] := (k[p,q] a).val

theorem matrix_eval (a : T[p,q]) :
    matrix a = (F[p,q]).map a.ofConv := by
  change rationalDefiningPointMatrix (quaternionicCompactProductDefining p q) a = _
  rw [rationalDefiningPointMatrix_eq,quaternionicCompactProductDefining_coefficients]

theorem matrix_blocks (a : T[p,q]) :
    O[p,q] (matrix a) =
      fromBlocks (quaternionicCompactSymplecticPointHom p (π[p,q] a).1).val 0 0
        (quaternionicCompactSymplecticPointHom q (π[p,q] a).2).val := by
  rw [quaternionicCompactSymplecticPointHom_matrix,quaternionicCompactSymplecticPointHom_matrix]
  exact quaternionicCompactProductPoints_blocks p q a

theorem matrix_injective :
    Function.Injective (matrix (p := p) (q := q)) := by
  intro a b h
  have he := (matrix_blocks a).symm.trans ((congrArg (O[p,q]) h).trans (matrix_blocks b))
  apply (π[p,q]).injective
  exact Prod.ext
    (quaternionicCompactSymplecticPointHom_injective _ (Subtype.ext (congrArg toBlocks₁₁ he)))
    (quaternionicCompactSymplecticPointHom_injective _ (Subtype.ext (congrArg toBlocks₂₂ he)))

theorem matrix_mul (a b : T[p,q]) : matrix (a*b) = matrix a * matrix b :=
  congrArg Subtype.val (map_mul (k[p,q]) a b)

theorem matrix_one : matrix (1 : T[p,q]) = 1 :=
  congrArg Subtype.val (map_one (k[p,q]))

theorem matrix_conjugation (a : T[p,q]) :
    matrix ((δ[p,q]).point a) = star (matrix a⁻¹) :=
  quaternionicCompactProductPoints_conjugation p q a

/-- The symplectic and signature equations for a complex compact point. -/
def preserves (X : M[p,q,ℂ]) : Prop :=
  X ∈ Matrix.symplecticGroup (I[p,q]) ℂ ∧
    signature (ε[p,q]) * X = X * signature (ε[p,q])

theorem matrix_preserves (a : T[p,q]) : preserves (matrix a) := by
  have h := quaternionicCompactProductPoints_commutes_signature p q a
  rw [quaternionicSignatureForm_complex] at h
  exact ⟨(k[p,q] a).property,h⟩

end CompactMatrices
end ClassicalFPP.SectionFive
