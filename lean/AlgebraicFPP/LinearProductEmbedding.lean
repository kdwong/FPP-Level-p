import SharedGK.Modules.Basic
import AlgebraicFPP.LinearGeneratedTori
import AlgebraicFPP.LinearGraphTangent
import AlgebraicFPP.ProductData
import AlgebraicFPP.ProductCompact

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

local notation "d₀" => corestrictRationalComodule («C» := E) (D := W) (r₂).toCoalgHom d

local notation "U" => linearGraph P M d b
local notation "S" => ((U) : Set (𝔨))
local notation "s₀" => restrict (A := A ⊗[ℝ] B) (S)
local notation "Z" => coordinate (A := A ⊗[ℝ] B) (S)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]

open ABPTV.InvariantDifferentials
/-- The two projections on the graph of the linear realization. -/
theorem linear_product_embedding
    (K : CompactRealization A) (L : CompactRealization B)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hu : Function.Bijective (tangentMatrix d b))
    (hr : ∀ t u, tangentMatrix d b u = M.φ (P.inclusion t) →
      tangentMatrix d b ((κ₂) u) = M.φ (P.inclusion ((κ₁) t))) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      (∀ X, tangentMatrix d' b X = M.φ ((p.upstairs P).inclusion X)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (s : (W) →ₐc[ℂ] DiagonalLaurentCoordinate I),
        (∀ j, coordinateTangentMap (A := W) (B := DiagonalLaurentCoordinate I) s (diagonalLaurentTangent j) ∈ (U)) →
        ∃ u : (ℂ ⊗[ℝ] A') →ₐc[ℂ] DiagonalLaurentCoordinate I,
          u.comp p.pullℂ = s.comp (r₁) := by
  letI := product_finite_type A B
  exact linear_generated_tori («W» := A ⊗[ℝ] B) P M d b (firstPull A B) (r₂) (U) (K.product L)
    (mem_linearGraph P M d b) K.algebraicPoints hc (linearGraph_real P M d b hr)
    (tangent_mem_linearGraph P M d b (K.product L).algebraicPoints)
    (linearGraph_projection P M d b hu)

end ClassicalFPP.CompactFactor
