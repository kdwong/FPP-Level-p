import ClassicalFPP.SectionTenCompactFactors

/-! Order reversal on an algebraic product pair. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


open RationalComodule
variable (F : RealFactors R P S)
local notation "K" => ℂ ⊗[ℝ] U
local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "G" => productPairCoordinates P.pairCoordinates S.pairCoordinates


namespace CompactFactors
variable {F} (b : CompactFactors F)

section
variable {X Y Z V : Type} [CommRing X] [CommRing Y] [CommRing Z] [CommRing V]
  [HopfAlgebra ℂ X] [HopfAlgebra ℂ Y] [HopfAlgebra ℂ Z] [HopfAlgebra ℂ V]
  (i : X →ₐc[ℂ] Y) (j : X →ₐc[ℂ] Z) (f : Y ≃ₐc[ℂ] Z) (a : Z ≃ₐc[ℂ] V)
  (hcomp : ∀ x, f (i x) = j x)

include hcomp in
private theorem tangent_coordinate (t : AlgebraicGroupLieAlgebra ℂ V) :
    coordinateTangentMap i (coordinateTangentMap (f.trans a).toBialgHom t) =
      coordinateTangentMap j (coordinateTangentMap a.toBialgHom t) := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional,coordinateTangentMap_functional,
    coordinateTangentMap_functional,coordinateTangentMap_functional]
  apply LinearMap.ext
  intro x
  change tangentFunctional V t (a (f (i x))) = tangentFunctional V t (a (j x))
  rw [hcomp]

include hcomp in
private theorem point_coordinate (p : V →ₐ[ℂ] ℂ) :
    (p.comp (f.trans a).toBialgHom.toAlgHom).comp i.toAlgHom =
      p.comp (a.toBialgHom.comp j).toAlgHom := by
  apply AlgHom.ext
  intro x
  change p (a (f (i x))) = p (a (j x))
  rw [hcomp]

end

/-- Interchanging the two factors preserves the compact action. -/
def swap : CompactFactors F.swap where
  a := (coordinateSwap B A).trans b.a
  tangent t := by
    change (F.e (R.inclusion t)).swap = _
    rw [b.tangent]
    have h₁ := tangent_coordinate (X := ℂ ⊗[ℝ] B) (Y := ℂ ⊗[ℝ] (B ⊗[ℝ] A)) (Z := J)
      (V := K) (productCoordinateInl B A) (productCoordinateInr A B) (coordinateSwap B A) b.a
      (fun x ↦ DFunLike.congr_fun (coordinateSwap_left B A) x) t
    have h₂ := tangent_coordinate (X := ℂ ⊗[ℝ] A) (Y := ℂ ⊗[ℝ] (B ⊗[ℝ] A)) (Z := J)
      (V := K) (productCoordinateInr B A) (productCoordinateInl A B) (coordinateSwap B A) b.a
      (fun x ↦ DFunLike.congr_fun (coordinateSwap_right B A) x) t
    exact Prod.ext (congrArg S.inclusion h₁.symm) (congrArg P.inclusion h₂.symm)
  adjoint p x := by
    change (F.e (atPoint p R.adjoint x)).swap = _
    rw [b.components,product_adjoint_atPoint]
    have h₁ := point_coordinate (X := ℂ ⊗[ℝ] B) (Y := ℂ ⊗[ℝ] (B ⊗[ℝ] A)) (Z := J)
      (V := K) (productCoordinateInl B A) (productCoordinateInr A B) (coordinateSwap B A) b.a
      (fun x ↦ DFunLike.congr_fun (coordinateSwap_left B A) x) p
    have h₂ := point_coordinate (X := ℂ ⊗[ℝ] A) (Y := ℂ ⊗[ℝ] (B ⊗[ℝ] A)) (Z := J)
      (V := K) (productCoordinateInr B A) (productCoordinateInl A B) (coordinateSwap B A) b.a
      (fun x ↦ DFunLike.congr_fun (coordinateSwap_right B A) x) p
    exact Prod.ext (congrArg (fun q ↦ atPoint q S.adjoint (F.e x).2) h₁.symm)
      (congrArg (fun q ↦ atPoint q P.adjoint (F.e x).1) h₂.symm)

end CompactFactors
end ClassicalFPP.SectionTen
