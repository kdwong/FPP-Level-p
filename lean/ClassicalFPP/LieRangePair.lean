import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Replace an injective Lie map of pairs by the inclusion of its range. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.GKModule

namespace ClassicalFPP.RationalInduction

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)

local notation "H" => j.range
local notation "e" => LieEquiv.ofInjective j hj

/-- The same pair written on the range of its Lie inclusion. -/
def lieRangePair (S : PairCoordinates A h) : PairCoordinates A H where
  inclusion := (e).toLieHom.comp S.inclusion
  adjoint := transport S.adjoint (e).symm.toLinearEquiv

private theorem range_incl_eq (x : H) : (H).incl x = j ((e).symm x) := by
  have he := congrArg Subtype.val ((e).apply_symm_apply x)
  exact he.symm

variable {P : PairCoordinates A g} {P₀ : PairCoordinates A h}

theorem lieRangePair_inclusion (hi : j.comp P₀.inclusion = P.inclusion) :
    (H).incl.comp (lieRangePair j hj P₀).inclusion = P.inclusion := by
  apply LieHom.ext
  intro D
  exact DFunLike.congr_fun hi D

theorem lieRangePair_adjoint
    (ha : (j.toLinearMap.rTensor A).comp P₀.adjoint.coact = P.adjoint.coact.comp j.toLinearMap) :
    ((H).incl.toLinearMap.rTensor A).comp (lieRangePair j hj P₀).adjoint.coact =
      P.adjoint.coact.comp (H).incl.toLinearMap := by
  letI := P₀.adjoint
  letI := P.adjoint
  letI := (lieRangePair j hj P₀).adjoint
  let E := transportHom P₀.adjoint (e).symm.toLinearEquiv
  let J : TauCeti.Comodule.Hom ℂ A h g := ⟨j.toLinearMap, ha⟩
  have hf : (J.comp E).toLinearMap = (H).incl.toLinearMap := by
    ext x
    exact (range_incl_eq j hj x).symm
  simpa only [hf, LinearMap.rTensor_def] using (J.comp E).map_coact

/-- An equivalence on joint modules over the original coordinate algebra. -/
def lieRangePairEquivalence (P₀ : PairCoordinates A h) (hA : AlgebraicPointsSeparate A) :
    GKModule.{u} (lieRangePair j hj P₀) ≌ GKModule.{u} P₀ := by
  apply SectionFour.pairCoordinateEquivalenceOfIso _ _ hA (BialgEquiv.refl ℂ A) (e)
  · intro D
    change e (P₀.inclusion D) = e (P₀.inclusion (coordinateTangentMap (BialgHom.id ℂ A) D))
    rw [coordinateTangentMap_id] <;> rfl
  · intro p x
    letI := P₀.adjoint
    letI := (lieRangePair j hj P₀).adjoint
    have he := atPoint_natural p ((e).symm.toLinearEquiv.toLinearMap)
      (transportHom P₀.adjoint (e).symm.toLinearEquiv).map_coact ((e) x)
    change atPoint p P₀.adjoint ((e).symm ((e) x)) =
      (e).symm (atPoint p (lieRangePair j hj P₀).adjoint ((e) x)) at he
    have hh := congrArg (e) he
    have hp : p.comp (BialgEquiv.refl ℂ A).toAlgEquiv.toAlgHom = p := by
      ext a
      rfl
    rw [hp]
    simpa only [LieEquiv.apply_symm_apply, LieEquiv.symm_apply_apply] using hh

/-- The two restrictions agree after the identification with the range. -/
def restrictLieRangeObjIso (hi : j.comp P₀.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp P₀.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hA : AlgebraicPointsSeparate A) (V : GKModule.{u} P) :
    (restrictLieFunctor (H).incl (lieRangePair_inclusion j hj hi) (lieRangePair_adjoint j hj ha)).obj V ≅
      (lieRangePairEquivalence j hj P₀ hA).inverse.obj ((restrictLieFunctor j hi ha).obj V) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ V.V) ⟨?_, ?_⟩
  · intro x v
    change V.action ((H).incl x) v = V.action (j ((e).symm x)) v
    rw [range_incl_eq j hj x]
  · symm
    apply colinear_of_algebraicPoints hA
    intro p v
    change atPoint p V.coaction v =
      atPoint p (corestrictRationalComodule (BialgHom.id ℂ A).toCoalgHom V.coaction) v
    rw [SectionFour.pairCoordinate_corestrict_atPoint] <;> rfl

variable {Q : PairCoordinates B g} {Q₀ : PairCoordinates B h}

/-- The same compact restriction after replacing the Lie inclusion by
the inclusion of its range. -/
def lieRangeCompactRestriction (s : PairCoordinates.CompactRestriction P₀ Q₀) :
    PairCoordinates.CompactRestriction (lieRangePair j hj P₀) (lieRangePair j hj Q₀) where
  coordinate := s.coordinate
  tangent := s.tangent
  inclusion_eq := by
    apply LieHom.ext
    intro D
    exact congrArg (e) (DFunLike.congr_fun s.inclusion_eq D)
  tangent_eq := s.tangent_eq
  adjoint_eq := by
    apply LinearMap.ext
    intro x
    apply ((e).symm.toLinearEquiv.rTensor B).injective
    let f := (e).symm.toLinearEquiv.toLinearMap
    letI := P₀.adjoint
    letI := Q₀.adjoint
    letI := (lieRangePair j hj P₀).adjoint
    letI := (lieRangePair j hj Q₀).adjoint
    have hP : f.rTensor A ((lieRangePair j hj P₀).adjoint.coact x) = P₀.adjoint.coact (f x) := by
      have h := LinearMap.congr_fun (transportHom P₀.adjoint (e).symm.toLinearEquiv).map_coact x
      exact h
    have hQ : f.rTensor B ((lieRangePair j hj Q₀).adjoint.coact x) = Q₀.adjoint.coact (f x) := by
      have h := LinearMap.congr_fun (transportHom Q₀.adjoint (e).symm.toLinearEquiv).map_coact x
      exact h
    change f.rTensor B ((lieRangePair j hj Q₀).adjoint.coact x) =
      f.rTensor B (s.coordinate.toCoalgHom.toLinearMap.lTensor H
        ((lieRangePair j hj P₀).adjoint.coact x))
    have hc : (f.rTensor B).comp (s.coordinate.toCoalgHom.toLinearMap.lTensor H) =
        (s.coordinate.toCoalgHom.toLinearMap.lTensor h).comp (f.rTensor A) := by
      apply TensorProduct.ext'
      intro z a
      rfl
    have hc' := LinearMap.congr_fun hc ((lieRangePair j hj P₀).adjoint.coact x)
    simp only [LinearMap.comp_apply] at hc'
    rw [hQ, hc', hP]
    exact LinearMap.congr_fun s.adjoint_eq ((e).symm x)

end ClassicalFPP.RationalInduction
