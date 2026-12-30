import AlgebraicFPP.GeneratedOrthogonalGraph
import AlgebraicFPP.GeneratedGraphCover
import AlgebraicFPP.GeneratedCompact
import AlgebraicFPP.GeneratedConnected

/-! Graph of the compact differential on the defining space in
an auxiliary compact group mapping to the given one. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule
open ABPTV Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A W g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing W] [HopfAlgebra ℝ W]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P : CartanPair A g) (i : A →ₐc[ℝ] W) (M : Matrix J J ℂ)
  (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra M)
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] W) V) (b : Basis J ℂ V)

local notation "C" => ℂ ⊗[ℝ] A
local notation "B" => ℂ ⊗[ℝ] W
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "π₀" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i
local notation "a₀" => P.inclusion.comp (coordinateTangentMap (π₀))

def orthogonalGraph : Submodule ℂ (𝔨) := by
  letI := d
  let f := (LinearMap.toMatrix b b).toLinearMap.comp (lieAction («B» := B) V).toLinearMap
  let h := (skewAdjointMatricesLieSubalgebra M).incl.comp (φ.toLieHom.comp (a₀))
  exact LinearMap.ker (f - h.toLinearMap)

local notation "U" => orthogonalGraph P i M φ d b

theorem mem_orthogonalGraph (D : 𝔨) :
    D ∈ (U) ↔
    (letI := d; LinearMap.toMatrix b b (lieAction V D) = (φ ((a₀) D)).val) :=
  sub_eq_zero

local notation "S" => ((U) : Set (𝔨))
local notation "s₀" => restrict (A := W) (S)
local notation "Z" => coordinate (A := W) (S)

theorem tangent_mem_orthogonalGraph (hw : AlgebraicPointsSeparate (ℂ ⊗[ℝ] W))
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (Z))) :
    coordinateTangentMap (s₀) E ∈ (U) := by
  let c := corestrictRationalComodule (π₀).toCoalgHom P.adjoint
  apply (mem_orthogonalGraph P i M φ d b _).mpr
  refine tangent_orthogonal_graph (A := W) hw (S) d b M c (a₀) φ ?_
    (fun D hD ↦ (mem_orthogonalGraph P i M φ d b D).mp hD) E
  intro D x
  change LinearMap.tensorComponent (tangentFunctional (B) D) (c.coact x) =
    ⁅P.inclusion (coordinateTangentMap (π₀) D),x⁆
  rw [← P.adjoint_differential, coordinateTangentMap_functional]
  exact corestrict_coactComponent (π₀).toCoalgHom P.adjoint (tangentFunctional (B) D) x

end ClassicalFPP.CompactFactor
