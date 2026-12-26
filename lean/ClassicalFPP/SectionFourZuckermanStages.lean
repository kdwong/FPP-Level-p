import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.PairCoordinates.CompactRestriction

universe u

variable {A B C g : Type u} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [CommRing C] [Bialgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {Q : PairCoordinates B g} {R : PairCoordinates C g}

/-- Composition of the actual compact restrictions at a fixed Lie algebra. -/
def stages (r : CompactRestriction P Q) (s : CompactRestriction Q R) :
    CompactRestriction P R where
  coordinate := s.coordinate.comp r.coordinate
  tangent := r.tangent.comp s.tangent
  inclusion_eq := by rw [s.inclusion_eq, r.inclusion_eq]; rfl
  tangent_eq Y := by
    change ((tangentFunctional C Y).comp s.coordinate.toCoalgHom.toLinearMap).comp
      r.coordinate.toCoalgHom.toLinearMap = _
    rw [s.tangent_eq, r.tangent_eq]
    rfl
  adjoint_eq := by
    rw [s.adjoint_eq, r.adjoint_eq]
    ext x
    change (TensorProduct.map LinearMap.id s.coordinate.toCoalgHom.toLinearMap)
      ((TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap)
        (P.adjoint.coact x)) = _
    rw [TensorProduct.map_map]
    rfl

end ClassicalFPP.PairCoordinates.CompactRestriction

namespace ClassicalFPP.GKModule

universe u

variable {A B C g : Type u} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [CommRing C] [Bialgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {Q : PairCoordinates B g} {R : PairCoordinates C g}
  (r : PairCoordinates.CompactRestriction P Q) (s : PairCoordinates.CompactRestriction Q R)

/-- Successive restrictions have the same Lie action and rational coaction
as restriction along the composite compact-group map. -/
def restrictCompactStages :
    restrictCompactFunctor r ⋙ restrictCompactFunctor s ≅
      restrictCompactFunctor (r.stages s) :=
  NatIso.ofComponents (fun X ↦ isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ⟨by
    intro x v
    rfl, by
    ext v
    change (TensorProduct.map LinearMap.id
      (s.coordinate.comp r.coordinate).toCoalgHom.toLinearMap) (X.coact v) =
      (TensorProduct.map LinearMap.id LinearMap.id)
        ((TensorProduct.map LinearMap.id s.coordinate.toCoalgHom.toLinearMap)
          ((TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap)
            (X.coact v)))
    simp only [TensorProduct.map_map]
    rfl⟩) (by intro X Y f; apply hom_ext; rfl)

/-- The algebraic Zuckerman functors compose by the uniqueness of the
right adjoint to compact restriction. -/
def zuckermanStages (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) :
    zuckermanFunctor (Q := R) hQ s.coordinate.toCoalgHom.toLinearMap ⋙
      zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap ≅
    zuckermanFunctor (Q := R) hP (r.stages s).coordinate.toCoalgHom.toLinearMap :=
  Adjunction.rightAdjointUniq
    (((restrictCompactZuckermanAdjunction r hP).comp
      (restrictCompactZuckermanAdjunction s hQ)).ofNatIsoLeft
        (restrictCompactStages r s))
    (restrictCompactZuckermanAdjunction (r.stages s) hP)

/-- Deriving the composite Zuckerman functor computes the derived functor
of the composite compact restriction. This does not identify a single
cohomological degree with an iterated derived degree. -/
def zuckermanStages_rightDerived
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hR : EnvelopingCoaction.PreservesBracket R.adjoint) (n : ℕ) :
    letI := enoughInjectives hR
    (zuckermanFunctor (Q := R) hQ s.coordinate.toCoalgHom.toLinearMap ⋙
      zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap).rightDerived n ≅
    (zuckermanFunctor (Q := R) hP
      (r.stages s).coordinate.toCoalgHom.toLinearMap).rightDerived n := by
  letI := enoughInjectives hR
  let e := zuckermanStages r s hP hQ
  exact
    { hom := e.hom.rightDerived n
      inv := e.inv.rightDerived n
      hom_inv_id := by
        rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
      inv_hom_id := by
        rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id] }

end ClassicalFPP.GKModule
