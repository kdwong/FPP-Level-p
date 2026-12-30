import SharedGK.Modules.Basic
import AlgebraicFPP.LinearProductEmbedding
import AlgebraicFPP.ProductSpinLift
import AlgebraicFPP.GraphCompactTorus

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

variable {I : Type} [Fintype I] [DecidableEq I] {D : CompactWeightData P} {e : Basis I ℂ D.h}
  (R : CompactTorusMap D e 1) (f : (ℂ ⊗[ℝ] B) →ₐc[ℂ] DiagonalLaurentCoordinate I)
local notation "T" => DiagonalLaurentCoordinate I
local notation "s" => productCoordinateLift A B (B := T) R.restrict f

theorem product_linear_graph
    (ht : ∀ j, tangentMatrix d b (coordinateTangentMap f (diagonalLaurentTangent j)) =
      M.φ (e j).val.val) (j : I) :
    coordinateTangentMap (A := W) (B := T) (s) (diagonalLaurentTangent j) ∈ (U) := by
  obtain ⟨ha,hb⟩ := product_spin_tangents A B (T₁ := T) R.restrict f (diagonalLaurentTangent j)
  rw [mem_linearGraph,ha,hb,R.tangent,one_smul,P.compactTangentEquiv_inclusion]
  exact ht j

include R in
/-- Simultaneous lift of the compact torus and the defining representation.
The prescribed periods are preserved without taking a multiple. -/
theorem product_linear_lift [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
    (K : CompactRealization A) (L : CompactRealization B)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hu : Function.Bijective (tangentMatrix d b))
    (hr : ∀ t u, tangentMatrix d b u = M.φ (P.inclusion t) →
      tangentMatrix d b ((κ₂) u) = M.φ (P.inclusion ((κ₁) t)))
    (ht : ∀ j, tangentMatrix d b (coordinateTangentMap f (diagonalLaurentTangent j)) =
      M.φ (e j).val.val) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      Nonempty (CompactTorusMap (p.weights D) e 1) ∧
      ∀ X, tangentMatrix d' b X = M.φ ((p.upstairs P).inclusion X) := by
  obtain ⟨Z',_,_,hZ,K',p,d',hk,hact,hl⟩ := linear_product_embedding P M d b K L hc hu hr
  refine ⟨Z',_,_,hZ,K',p,d',hk,?_,hact⟩
  obtain ⟨u,hu'⟩ := hl (s) (product_linear_graph P M d b R f ht)
  exact p.compact_torus_of_lift R u
    (hu'.trans (productCoordinateLift_inl A B (B := T) R.restrict f))

end ClassicalFPP.CompactFactor
