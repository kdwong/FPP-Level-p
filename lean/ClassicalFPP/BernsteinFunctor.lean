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
  {P : PairCoordinates C g} {Q : PairCoordinates B g} (r : PairCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "IndObj" => bernsteinGKModule D hD hDfin S hS hSfin r hP hQ
local notation "IndMap" => bernsteinMap D hD hDfin S hS hSfin r hP hQ

/-- The Bernstein functor between the categories of algebraic joint modules. -/
def bernsteinFunctor : GKModule.{u} Q ⥤ GKModule.{u} P where
  obj X := IndObj X
  map {X _Y} f := GKModule.ofMap
    (IndMap X (GKModule.linearMap f) (GKModule.morphism_intertwines f))
    (bernsteinMap_pairIntertwines D hD hDfin S hS hSfin r hP hQ X _ _)
  map_id X := GKModule.hom_ext (bernsteinMap_id D hD hDfin S hS hSfin r hP hQ X (GKModule.intertwines_id X))
  map_comp {X _Y _Z} f k := GKModule.hom_ext (bernsteinMap_comp D hD hDfin S hS hSfin r hP hQ X
    (GKModule.linearMap f) (GKModule.morphism_intertwines f)
    (GKModule.linearMap k) (GKModule.morphism_intertwines k)
    (GKModule.morphism_intertwines (f ≫ k)))

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ

instance bernsteinFunctor_additive : (Ind).Additive where
  map_add := by
    intro X Y f k
    apply GKModule.hom_ext
    let A := action S hS hSfin hQ X
    let L : algebra S hS hSfin Q hQ →ₗ[ℂ] Module.End ℂ X.V :=
      { toFun := A, map_add' := map_add A, map_smul' := map_smul A }
    refine BalancedTensor.hom_ext (restrictionRightLinear D hD hDfin S hS hSfin r hP hQ) L
      (f := GKModule.linearMap ((Ind).map (f + k)))
      (g := GKModule.linearMap ((Ind).map f + (Ind).map k)) ?_
    intro a x
    let m := bernsteinTmul D hD hDfin S hS hSfin r hP hQ Y a
    change m (GKModule.linearMap f x + GKModule.linearMap k x) =
      m (GKModule.linearMap f x) + m (GKModule.linearMap k x)
    simp only [m, bernsteinTmul, BalancedTensor.mk, TensorProduct.tmul_add, map_add]


end ClassicalFPP.PairHecke
