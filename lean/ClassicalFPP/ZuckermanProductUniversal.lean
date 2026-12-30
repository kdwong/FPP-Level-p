import ClassicalFPP.ZuckermanProductCounit
import ClassicalFPP.ZuckermanProductContractions
import ClassicalFPP.ZuckermanProductLiftedActions

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 207000

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] inflate restrictCompact restrictLieFunctor
attribute [local implicit_reducible] zuckermanFunctor productPairTensorRight

universe u

variable {A B C g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing C] [HopfAlgebra ℝ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) g} [Q.Presentation]
  (T : GKCoordinates (ℂ ⊗[ℝ] C) h) [T.Presentation] (r : GKCoordinates.CompactRestriction P Q)

local notation "PP" => productPairCoordinates P T
local notation "QQ" => productPairCoordinates Q T
local notation "rr" => productPairCoordinates_restrictFirst P T r

open ProductZuckerman
attribute [local instance] ProductZuckerman.productCoordinatePointGroup

/-- The exterior tensor of a linear map, with the two product modules
specified as source and target. -/
abbrev productPairMapRight
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation]
    (Q : GKCoordinates (ℂ ⊗[ℝ] B) g) [Q.Presentation]
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (G : Representations.{u} P) (Y : Representations.{u} Q) (N : Representations.{u} T)
    (e : G.V →ₗ[ℂ] Y.V) :
    (productPairTensor P T hAc G N).V →ₗ[ℂ] (productPairTensor Q T hBc Y N).V :=
  e.rTensor N.V

/-- The degree-zero Zuckerman comparison preserves the full exterior
action. The evaluating morphism is the tensor of the central counit
with the identity of the unchanged module. -/
theorem isZuckerman_productPairTensor
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Y : Representations.{u} Q) (N : Representations.{u} T) :
    IsZuckerman (P := productPairCoordinates P T) (Q := productPairCoordinates Q T) (rr).coordinate.toCoalgHom.toLinearMap
      (productPairTensor Q T hBc Y N)
      (productPairTensor P T hAc (Y.zuckermanModule (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap) N)
      (productPairMapRight T P Q hAc hBc
        (Y.zuckermanModule (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap) Y N
        (Y.zuckermanCounit (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap)) := by
  let G := Y.zuckermanModule (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
  let e := Y.zuckermanCounit (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
  have he := (isZuckerman_zuckermanModule (P := P) (Q := Q) Y hP r.coordinate.toCoalgHom.toLinearMap).1
  constructor
  · exact rTensor_intertwines_restriction T r hAc hBc G Y N e he
  · intro X f hf
    change X.V →ₗ[ℂ] Y.V ⊗[ℂ] N.V at f
    obtain ⟨F, hFe, hF⟩ := exists_zuckermanTensorLift (leftPart T X) Y hP r.coordinate.toCoalgHom.toLinearMap f
      (contractions_of_product_restriction T r hB hBc X Y N f hf)
    change X.V →ₗ[ℂ] G.V ⊗[ℂ] N.V at F
    change (e.rTensor N.V).comp F = f at hFe
    change ∀ l : Module.Dual ℂ N.V,
      (leftPart T X).Intertwines G ((LinearMap.tensorComponent l).comp F) at hF
    refine ⟨F, ⟨?_, hFe⟩, ?_⟩
    · apply lifted_product_intertwines T r hA hAc hBc X Y G N f hf F hF
      intro a b ha hab
      apply exterior_intertwines_of_counit T r X Y hP N F hF a b ha
      change ((e.rTensor N.V).comp F).comp a = (b.lTensor Y.V).comp ((e.rTensor N.V).comp F)
      rwa [hFe]
    · intro F' hF'
      apply zuckermanTensorLift_unique (leftPart T X) Y hP r.coordinate.toCoalgHom.toLinearMap _ hF
        (hF'.2.trans hFe.symm)
      exact contractions_of_product_intertwiner T hA hAc X G N F' hF'.1

end ClassicalFPP.Representations
