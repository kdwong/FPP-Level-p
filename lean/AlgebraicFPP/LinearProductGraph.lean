import SharedGK.Modules.Basic
import AlgebraicFPP.GeneratedLinearGraph
import AlgebraicFPP.TangentRestrictionFormula
import AlgebraicFPP.OrthogonalProductGraph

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

/-- The graph of the compact tangent action in the two factors. -/
def linearGraph : Submodule ℂ (𝔨) := by
  letI := d
  let f := (LinearMap.toMatrix b b).toLinearMap.comp
    ((lieAction («B» := E) V).comp (π₂)).toLinearMap
  let h := M.φ.comp (P.inclusion.comp (π₁))
  exact LinearMap.ker (f - h.toLinearMap)

local notation "U" => linearGraph P M d b
local notation "S" => ((U) : Set (𝔨))
local notation "s₀" => restrict (A := A ⊗[ℝ] B) (S)
local notation "Z" => coordinate (A := A ⊗[ℝ] B) (S)

theorem mem_linearGraph (D : 𝔨) :
    D ∈ (U) ↔ tangentMatrix d b ((π₂) D) = M.φ (P.inclusion ((π₁) D)) :=
  sub_eq_zero

theorem linearGraph_real
    (h : ∀ t u, tangentMatrix d b u = M.φ (P.inclusion t) →
      tangentMatrix d b ((κ₂) u) = M.φ (P.inclusion ((κ₁) t))) :
    ∀ X ∈ (U), (κ) X ∈ (U) := by
  intro X hX
  rw [mem_linearGraph,tangent_inl_real,tangent_inr_real]
  exact h _ _ ((mem_linearGraph P M d b _).mp hX)

theorem linearGraph_projection (h : Function.Bijective (tangentMatrix d b)) (t : 𝔨₁) :
    ∃! X, X ∈ (U) ∧ (π₁) X = t :=
  product_graph_unique A B (fun Y ↦ M.φ (P.inclusion Y))
    (tangentMatrix d b) h (S) (mem_linearGraph P M d b) t

end ClassicalFPP.CompactFactor
