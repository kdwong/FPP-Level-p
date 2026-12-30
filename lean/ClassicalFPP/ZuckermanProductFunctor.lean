import ClassicalFPP.ZuckermanNaturalIso
import ClassicalFPP.ZuckermanProductNaturality

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000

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

/-- The degree-zero comparison is natural in the module for the first
pair. It is the comparison over the original inducing counit. -/
def zuckermanProductIso
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hPP : EnvelopingCoaction.PreservesBracket (PP).adjoint) (N : Representations.{u} T) :
    zuckermanFunctor.{u, u} hP r.coordinate.toCoalgHom.toLinearMap ⋙ productPairTensorRight P T hAc N ≅
      productPairTensorRight Q T hBc N ⋙
        zuckermanFunctor.{u, u} hPP (rr).coordinate.toCoalgHom.toLinearMap := by
  refine zuckermanNaturalIso (P := PP) (Q := QQ) hPP (rr).coordinate.toCoalgHom.toLinearMap
    (productPairTensorRight Q T hBc N)
    (zuckermanFunctor (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap ⋙
      productPairTensorRight P T hAc N)
    (fun Y ↦ productPairMapRight T P Q hAc hBc (Y.zuckermanModule (P := P)
      (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap) Y N
        (Y.zuckermanCounit (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap))
    (fun Y ↦ isZuckerman_productPairTensor T r hA hB hAc hBc hP Y N) ?_
  intro Y Y' f
  let k (Z : Representations.{u} Q) :=
    isZuckerman_zuckermanModule (P := P) (Q := Q) Z hP r.coordinate.toCoalgHom.toLinearMap
  exact productPairMapRight_naturality (P := P) (Q := Q) T hAc hBc N
    (Y.zuckermanCounit (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap)
    (Y'.zuckermanCounit (P := P) (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap)
    ((k Y).map (k Y') f) f ((k Y).counit_map (k Y') f)

/-- The product comparison in derived degree `n`. It suffices that
the exterior tensor functor preserve injectives after restriction of
the exterior Lie algebra, with the corresponding restriction on
the target detecting isomorphisms. -/
def zuckermanDerivedProductIsoObj
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hPP : EnvelopingCoaction.PreservesBracket (PP).adjoint)
    (hQQ : EnvelopingCoaction.PreservesBracket (QQ).adjoint)
    (N : Representations.{u} T)
    {D₀ C₀ : Type*} [Category* D₀] [Abelian D₀] [Category* C₀] [Abelian C₀]
    (R : Representations.{u} (PP) ⥤ D₀) (S : Representations.{u} (QQ) ⥤ C₀) {Γ₀ : C₀ ⥤ D₀}
    [R.Additive] [S.Additive] [Γ₀.Additive] [R.PreservesHomology] [S.PreservesHomology]
    [R.ReflectsIsomorphisms] [S.PreservesInjectiveObjects]
    [(productPairTensorRight Q T hBc N ⋙ S).PreservesInjectiveObjects]
    (ξ : zuckermanFunctor.{u, u} hPP (rr).coordinate.toCoalgHom.toLinearMap ⋙ R ≅ S ⋙ Γ₀)
    (Y : Representations.{u} Q) (n : ℕ) :
    productPairTensor P T hAc ((zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n).obj Y) N ≅
      (zuckermanDerived hPP hQQ (rr).coordinate.toCoalgHom.toLinearMap n).obj
        (productPairTensor Q T hBc Y N) := by
  letI := enoughInjectives hQ
  letI := enoughInjectives hQQ
  exact RightDerived.projectionIsoObjAfterRestriction
    (productPairTensorRight P T hAc N) (productPairTensorRight Q T hBc N) R S
    (InjectiveResolution.of Y) (InjectiveResolution.of (productPairTensor Q T hBc Y N))
    (zuckermanProductIso T r hA hB hAc hBc hP hPP N) ξ n


end ClassicalFPP.Representations
