import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.PointRepresentation
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import Mathlib.Algebra.Lie.Prod

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Pairs

variable {C g h : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- The first compact factor acts trivially on the second Lie factor. -/
def leftProductPair (Q : AlgebraicPair C g) : AlgebraicPair C (g × h) where
  inclusion := (LieHom.inl ℂ g h).comp Q.inclusion
  adjoint := product Q.adjoint (trivial : TauCeti.Comodule ℂ C h)

/-- The second compact factor acts trivially on the first Lie factor. -/
def rightProductPair (Q : AlgebraicPair C h) : AlgebraicPair C (g × h) where
  inclusion := (LieHom.inr ℂ g h).comp Q.inclusion
  adjoint := product (trivial : TauCeti.Comodule ℂ C g) Q.adjoint

private theorem leftProductPair_inl (Q : AlgebraicPair C g) :
    ((LieHom.inl ℂ g h).toLinearMap.rTensor C).comp Q.adjoint.coact =
      (leftProductPair (h := h) Q).adjoint.coact.comp (LieHom.inl ℂ g h).toLinearMap := by
  let _ := Q.adjoint
  let d : TauCeti.Comodule ℂ C h := trivial
  let _ := d
  let _ := product Q.adjoint d
  exact (productLift Q.adjoint d (Hom.id ℂ C g) 0).map_coact

private theorem rightProductPair_inr (Q : AlgebraicPair C h) :
    ((LieHom.inr ℂ g h).toLinearMap.rTensor C).comp Q.adjoint.coact =
      (rightProductPair (g := g) Q).adjoint.coact.comp (LieHom.inr ℂ g h).toLinearMap := by
  let _ := Q.adjoint
  let d : TauCeti.Comodule ℂ C g := trivial
  let _ := d
  let _ := product d Q.adjoint
  exact (productLift d Q.adjoint 0 (Hom.id ℂ C h)).map_coact

private theorem atPoint_product
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)
    (p : C →ₐ[ℂ] ℂ) (v : V × W) :
    atPoint p (product c d) v = (atPoint p c v.1, atPoint p d v.2) := by
  let _ := c
  let _ := d
  let _ := product c d
  apply Prod.ext
  · exact (atPoint_natural p (productFst c d).toLinearMap (productFst c d).map_coact v).symm
  · exact (atPoint_natural p (productSnd c d).toLinearMap (productSnd c d).map_coact v).symm

private theorem atPoint_trivial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : C →ₐ[ℂ] ℂ) (v : V) : atPoint p (trivial : TauCeti.Comodule ℂ C V) v = v := by
  change LinearMap.tensorComponent p.toLinearMap (v ⊗ₜ[ℂ] (1 : C)) = v
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]

private theorem leftProductPair_mixed (Q : AlgebraicPair C g) (p : C →ₐ[ℂ] ℂ) (Y : h) :
    atPoint p (leftProductPair (h := h) Q).adjoint (0, Y) = (0, Y) := by
  change atPoint p (product Q.adjoint (trivial : TauCeti.Comodule ℂ C h)) (0, Y) = _
  simp only [atPoint_product, atPoint_trivial, map_zero]

private theorem rightProductPair_mixed (Q : AlgebraicPair C h) (p : C →ₐ[ℂ] ℂ) (Z : g) :
    atPoint p (rightProductPair (g := g) Q).adjoint (Z, 0) = (Z, 0) := by
  change atPoint p (product (trivial : TauCeti.Comodule ℂ C g) Q.adjoint) (Z, 0) = _
  simp only [atPoint_product, atPoint_trivial, map_zero]

end Pairs

section Restrictions

universe u

variable {C D g h : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : AlgebraicPair C (g × h)}

/-- The first factor restriction in Corollary 10.2, on the original vector space. -/
@[instance_reducible] def leftProductPairRestriction (Q : AlgebraicPair D g)
    (r : AlgebraicPair.CompactRestriction P (leftProductPair (h := h) Q))
    (X : PairModule.{u} P) : PairModule.{u} Q :=
  let Y := PairModule.inflate (LieHom.inl ℂ g h) rfl (leftProductPair_inl Q)
    (PairModule.restrictCompact r X)
  { V := X.V
    action := X.action.comp (LieHom.inl ℂ g h)
    coaction := (PairModule.restrictCompact r X).coaction
    differential := Y.differential
    covariance := Y.covariance }

/-- The second factor restriction in Corollary 10.2, on the original vector space. -/
@[instance_reducible] def rightProductPairRestriction (Q : AlgebraicPair D h)
    (r : AlgebraicPair.CompactRestriction P (rightProductPair (g := g) Q))
    (X : PairModule.{u} P) : PairModule.{u} Q :=
  let Y := PairModule.inflate (LieHom.inr ℂ g h) rfl (rightProductPair_inr Q)
    (PairModule.restrictCompact r X)
  { V := X.V
    action := X.action.comp (LieHom.inr ℂ g h)
    coaction := (PairModule.restrictCompact r X).coaction
    differential := Y.differential
    covariance := Y.covariance }

private theorem restriction_adjoint_atPoint
    {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    {S : AlgebraicPair C L} {T : AlgebraicPair D L}
    (r : AlgebraicPair.CompactRestriction S T) (p : D →ₐ[ℂ] ℂ) (Z : L) :
    atPoint p T.adjoint Z = atPoint (p.comp r.coordinate.toAlgHom) S.adjoint Z := by
  change LinearMap.tensorComponent p.toLinearMap (T.adjoint.coact Z) = _
  rw [LinearMap.congr_fun r.adjoint_eq]
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (S.adjoint.coact Z)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

/-- The first compact restriction fixes the second Lie factor in the original pair. -/
theorem leftProductPairRestriction_mixed_adjoint (Q : AlgebraicPair D g)
    (r : AlgebraicPair.CompactRestriction P (leftProductPair (h := h) Q))
    (p : D →ₐ[ℂ] ℂ) (Y : h) :
    atPoint (p.comp r.coordinate.toAlgHom) P.adjoint (0, Y) = (0, Y) :=
  (restriction_adjoint_atPoint r p (0, Y)).symm.trans (leftProductPair_mixed Q p Y)

/-- The second compact restriction fixes the first Lie factor in the original pair. -/
theorem rightProductPairRestriction_mixed_adjoint (Q : AlgebraicPair D h)
    (r : AlgebraicPair.CompactRestriction P (rightProductPair (g := g) Q))
    (p : D →ₐ[ℂ] ℂ) (Z : g) :
    atPoint (p.comp r.coordinate.toAlgHom) P.adjoint (Z, 0) = (Z, 0) :=
  (restriction_adjoint_atPoint r p (Z, 0)).symm.trans (rightProductPair_mixed Q p Z)

end Restrictions

end ClassicalFPP
