import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Replace an injective Lie map of pairs by the inclusion of its range. -/

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalInduction

open PairModule

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)

local notation "H" => j.range
local notation "e" => LieEquiv.ofInjective j hj

/-- The same pair written on the range of its Lie inclusion. -/
def lieRangePair (S : AlgebraicPair A h) : AlgebraicPair A H where
  inclusion := (e).toLieHom.comp S.inclusion
  adjoint := transport S.adjoint (e).symm.toLinearEquiv

private theorem range_incl_eq (x : H) : (H).incl x = j ((e).symm x) := by
  have he := congrArg Subtype.val ((e).apply_symm_apply x)
  exact he.symm

variable {P : AlgebraicPair A g} {P₀ : AlgebraicPair A h}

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
  let E : TauCeti.Comodule.Hom ℂ A H h := transportHom P₀.adjoint (e).symm.toLinearEquiv
  let J : TauCeti.Comodule.Hom ℂ A h g := ⟨j.toLinearMap, ha⟩
  have hf : (J.comp E).toLinearMap = (H).incl.toLinearMap := by
    ext x
    exact (range_incl_eq j hj x).symm
  simpa only [LinearMap.rTensor_def, hf] using (J.comp E).map_coact

/-- An equivalence on pair modules over the original coordinate algebra. -/
def lieRangePairEquivalence (P₀ : AlgebraicPair A h) (hA : AlgebraicPointsSeparate A) :
    PairModule.{u} (lieRangePair j hj P₀) ≌ PairModule.{u} P₀ := by
  apply SectionFour.pairCoordinateEquivalenceOfIso _ _ hA (BialgEquiv.refl ℂ A) (e)
  · intro D
    change e (P₀.inclusion D) = e (P₀.inclusion (coordinateTangentMap (BialgHom.id ℂ A) D))
    rw [coordinateTangentMap_id] <;> rfl
  · intro p x
    letI := P₀.adjoint
    letI := (lieRangePair j hj P₀).adjoint
    let E : TauCeti.Comodule.Hom ℂ A H h := transportHom P₀.adjoint (e).symm.toLinearEquiv
    have he := (atPoint_natural p E.toLinearMap E.map_coact ((e) x)).symm
    change (e).symm (atPoint p (lieRangePair j hj P₀).adjoint ((e) x)) =
      atPoint p P₀.adjoint ((e).symm ((e) x)) at he
    have hh := congrArg (e) he
    have hp : p.comp (BialgEquiv.refl ℂ A).toAlgEquiv.toAlgHom = p :=
      AlgHom.ext fun _ ↦ rfl
    simpa only [hp, LieEquiv.apply_symm_apply, LieEquiv.symm_apply_apply] using hh.symm

/-- The two restrictions agree after the identification with the range. -/
def restrictLieRangeObjIso (hi : j.comp P₀.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp P₀.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hA : AlgebraicPointsSeparate A) (V : PairModule.{u} P) :
    (restrictLieFunctor (H).incl (lieRangePair_inclusion j hj hi) (lieRangePair_adjoint j hj ha)).obj V ≅
      (lieRangePairEquivalence j hj P₀ hA).inverse.obj ((restrictLieFunctor j hi ha).obj V) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ V.V) ⟨?_, ?_⟩
  · intro x v
    change V.action ((H).incl x) v = V.action (j ((e).symm x)) v
    rw [range_incl_eq j hj x]
  · symm
    apply colinear_of_algebraicPoints hA
    intro p v
    change V.V at v
    change atPoint p V.coaction v =
      atPoint p (corestrictRationalComodule (BialgHom.id ℂ A).toCoalgHom V.coaction) v
    have hp : p.comp (BialgHom.id ℂ A).toAlgHom = p := AlgHom.ext fun _ ↦ rfl
    simpa only [hp] using
      (SectionFour.pairCoordinate_corestrict_atPoint (BialgHom.id ℂ A) V.coaction p v).symm

variable {Q : AlgebraicPair B g} {Q₀ : AlgebraicPair B h}

/-- The same compact restriction after replacing the Lie inclusion by
the inclusion of its range. -/
def lieRangeCompactRestriction (s : AlgebraicPair.CompactRestriction P₀ Q₀) :
    AlgebraicPair.CompactRestriction (lieRangePair j hj P₀) (lieRangePair j hj Q₀) where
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
    let p : TauCeti.Comodule.Hom ℂ A H h := transportHom P₀.adjoint (e).symm.toLinearEquiv
    let q : TauCeti.Comodule.Hom ℂ B H h := transportHom Q₀.adjoint (e).symm.toLinearEquiv
    have hP : f.rTensor A ((lieRangePair j hj P₀).adjoint.coact x) =
        P₀.adjoint.coact ((e).symm x) := p.map_coact_apply x
    have hQ : f.rTensor B ((lieRangePair j hj Q₀).adjoint.coact x) =
        Q₀.adjoint.coact ((e).symm x) := q.map_coact_apply x
    change f.rTensor B ((lieRangePair j hj Q₀).adjoint.coact x) =
      f.rTensor B (s.coordinate.toCoalgHom.toLinearMap.lTensor H
        ((lieRangePair j hj P₀).adjoint.coact x))
    have hc : (f.rTensor B).comp (s.coordinate.toCoalgHom.toLinearMap.lTensor H) =
        (s.coordinate.toCoalgHom.toLinearMap.lTensor h).comp (f.rTensor A) := by
      apply TensorProduct.ext'
      intro z a
      rfl
    rw [hQ, ← LinearMap.comp_apply, hc, LinearMap.comp_apply, hP]
    exact LinearMap.congr_fun s.adjoint_eq ((e).symm x)

end ClassicalFPP.RationalInduction
