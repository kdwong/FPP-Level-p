import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTorusLift
import AlgebraicFPP.DoubledColumnTorus

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionNine LieAlgebra
open ABPTV

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
local notation "C" => ℂ ⊗[ℝ] A
local notation "E" => ℂ ⊗[ℝ] B
local notation "W" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (C)
local notation "𝔨₂" => AlgebraicGroupLieAlgebra ℂ (E)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (W)
local notation "r₁" => productCoordinateInl A B
local notation "r₂" => productCoordinateInr A B
local notation "π₁" => coordinateTangentMap (A := C) (B := W) (r₁)
local notation "π₂" => coordinateTangentMap (A := E) (B := W) (r₂)
local notation "κ₁" => (CoordinateConjugation.complexification A).tangent
local notation "κ₂" => (CoordinateConjugation.complexification B).tangent
local notation "κ" => (CoordinateConjugation.complexification (A ⊗[ℝ] B)).tangent

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J V : Type} [Fintype J] [DecidableEq J] [Nonempty J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P : CartanPair A g) (M : MatrixRealization (ℂ ⊗[ℝ] g) J)
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) V) (b : Basis J ℂ V)

local notation "d₀" => corestrictRationalComodule (r₂).toCoalgHom d

local notation "U" => linearGraph P M d b
local notation "S" => ((U) : Set (𝔨))
local notation "s₀" => restrict (A := A ⊗[ℝ] B) (S)
local notation "Z" => coordinate (A := A ⊗[ℝ] B) (S)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {D : CompactWeightData P}
  {e : Basis I ℂ D.h}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]

theorem lift_integral_columns
    (K : CompactRealization A) (L : CompactRealization B)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hu : Function.Bijective (tangentMatrix d b))
    (hr : ∀ t u, tangentMatrix d b u = M.φ (P.inclusion t) →
      tangentMatrix d b ((κ₂) u) = M.φ (P.inclusion ((κ₁) t)))
    (hf : ∀ p : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ), pointRepresentation d p = 1 → p = 1)
    (R : CompactTorusMap D e 1) (a : I → J → ℤ)
    (ha : ∀ i, M.φ (e i).val.val = Matrix.diagonal (fun j ↦ (a i j : ℂ))) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      Nonempty (CompactTorusMap (p.weights D) e 1) ∧
      ∀ X, tangentMatrix d' b X = M.φ ((p.upstairs P).inclusion X) := by
  obtain ⟨f,hf'⟩ := primitive_column_torus d b hu hf a
  exact product_linear_lift P M d b R f K L hc hu hr
    (fun i ↦ (hf' i).trans (ha i).symm)

end ClassicalFPP.CompactFactor
