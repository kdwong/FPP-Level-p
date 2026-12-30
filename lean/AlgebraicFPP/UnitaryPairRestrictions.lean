import AlgebraicFPP.ClosedCompactRestriction
import ClassicalFPP.UnitaryBlockInduction
import ClassicalFPP.TensorColinearFactor

/-! Restriction of a chain of algebraic pairs to a compact subgroup. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
open ABPTV
variable {A g h t D : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] [LieRing t] [LieAlgebra ℂ t]

theorem compactPullback_restriction (P : GKCoordinates A g) (r : A →ₐc[ℂ] D) :
    PairCompactRestriction P (compactPullback P r) r :=
  ⟨⟨coordinateTangentMap r,fun Z ↦ coordinateTangentMap_functional r Z,rfl⟩,rfl⟩

theorem PairLieInclusion.pull {P : GKCoordinates A g} {Q : GKCoordinates A h}
    {j : h →ₗ⁅ℂ⁆ g} (hj : PairLieInclusion Q P j) (r : A →ₐc[ℂ] D) :
    PairLieInclusion (compactPullback Q r) (compactPullback P r) j := by
  constructor
  · exact congrArg (fun e ↦ LieHom.comp e (coordinateTangentMap r)) hj.1
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun hj.2 x
  change TensorProduct.map j.toLinearMap LinearMap.id (Q.adjoint.coact x) =
    P.adjoint.coact (j x) at e
  let a := r.toCoalgHom.toLinearMap
  change TensorProduct.map j.toLinearMap LinearMap.id
      (TensorProduct.map LinearMap.id a (Q.adjoint.coact x)) =
    TensorProduct.map LinearMap.id a (P.adjoint.coact (j x))
  rw [← e,TensorProduct.map_map,TensorProduct.map_map]
  simp only [LinearMap.comp_id,LinearMap.id_comp]

theorem PairLieInclusion.through {P : GKCoordinates A g} {Q : GKCoordinates A h}
    {T : GKCoordinates A t} {j : h →ₗ⁅ℂ⁆ g} {u : t →ₗ⁅ℂ⁆ g}
    (hj : PairLieInclusion Q P j) (hu : PairLieInclusion T P u)
    (hi : Function.Injective j) (f : t →ₗ⁅ℂ⁆ h) (he : j.comp f = u) :
    PairLieInclusion T Q f := by
  constructor
  · apply LieHom.ext
    intro X
    apply hi
    exact (congrArg (fun m : t →ₗ⁅ℂ⁆ g ↦ m (T.inclusion X)) he).trans
      ((DFunLike.congr_fun hu.1 X).trans (DFunLike.congr_fun hj.1 X).symm)
  exact rTensor_colinear_of_injective_factor j.toLinearMap hi f.toLinearMap u.toLinearMap
    T.adjoint.coact Q.adjoint.coact P.adjoint.coact
    (congrArg LieHom.toLinearMap he) hj.2 hu.2

end UnitaryMatrixCoordinates

end ClassicalFPP
