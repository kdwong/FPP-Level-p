import ClassicalFPP.BernsteinCompact
import ClassicalFPP.PairCategory

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : AlgebraicPair C g} {Q : AlgebraicPair B g} (r : AlgebraicPair.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "IndObj" => bernsteinPairModule D hD hDfin S hS hSfin r hP hQ
local notation "IndMap" => bernsteinMap D hD hDfin S hS hSfin r hP hQ

/-- The Bernstein functor between the categories of algebraic pair modules. -/
def bernsteinFunctor : PairModule.{u} Q ⥤ PairModule.{u} P where
  obj X := IndObj X
  map {X _Y} f := PairModule.ofMap
    (IndMap X (PairModule.linearMap f) (PairModule.morphism_intertwines f))
    (bernsteinMap_pairIntertwines D hD hDfin S hS hSfin r hP hQ X _ _)
  map_id X := PairModule.hom_ext (bernsteinMap_id D hD hDfin S hS hSfin r hP hQ X (PairModule.intertwines_id X))
  map_comp {X _Y _Z} f k := PairModule.hom_ext (bernsteinMap_comp D hD hDfin S hS hSfin r hP hQ X
    (PairModule.linearMap f) (PairModule.morphism_intertwines f)
    (PairModule.linearMap k) (PairModule.morphism_intertwines k)
    (PairModule.morphism_intertwines (f ≫ k)))

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ

instance bernsteinFunctor_additive : (Ind).Additive where
  map_add := by
    intro X Y f k
    apply PairModule.hom_ext
    let A := action S hS hSfin hQ X
    let L : algebra S hS hSfin Q hQ →ₗ[ℂ] Module.End ℂ X.V :=
      { toFun := A, map_add' := map_add A, map_smul' := map_smul A }
    refine BalancedTensor.hom_ext (restrictionRightLinear D hD hDfin S hS hSfin r hP hQ) L
      (f := PairModule.linearMap ((Ind).map (f + k)))
      (g := PairModule.linearMap ((Ind).map f + (Ind).map k)) ?_
    intro a x
    let m := bernsteinTmul D hD hDfin S hS hSfin r hP hQ Y a
    change m (PairModule.linearMap f x + PairModule.linearMap k x) =
      m (PairModule.linearMap f x) + m (PairModule.linearMap k x)
    simp only [m, bernsteinTmul, BalancedTensor.mk, TensorProduct.tmul_add, map_add]


end ClassicalFPP.PairHecke
