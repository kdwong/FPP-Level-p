import ClassicalFPP.PairRestrictedDualRestriction
import ClassicalFPP.LieRangePair

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory LieAlgebra ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {G : GKCoordinates A g} [G.Presentation] {G₀ : GKCoordinates B g} [G₀.Presentation]
  {L : GKCoordinates A l} [L.Presentation] {L₀ : GKCoordinates B l} [L₀.Presentation]
  (j : l →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
  (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
  (ji : j.comp L.inclusion = G.inclusion)
  (ja : j.toLinearMap.rTensor A ∘ₗ L.adjoint.coact = G.adjoint.coact ∘ₗ j.toLinearMap)
  (ji₀ : j.comp L₀.inclusion = G₀.inclusion)
  (ja₀ : j.toLinearMap.rTensor B ∘ₗ L₀.adjoint.coact = G₀.adjoint.coact ∘ₗ j.toLinearMap)

local notation "E" => lieRangePairEquivalence j hj L hA
local notation "E₀" => lieRangePairEquivalence j hj L₀ hB
local notation "T" => restrictLieFunctor j.range.incl (lieRangePair_inclusion j hj ji) (lieRangePair_adjoint j hj ja)
local notation "T₀" => restrictLieFunctor j.range.incl (lieRangePair_inclusion j hj ji₀) (lieRangePair_adjoint j hj ja₀)
local notation "J" => restrictLieFunctor j ji ja
local notation "J₀" => restrictLieFunctor j ji₀ ja₀

/-- Restriction along an injective Lie map is restriction to its range
followed by the equivalence of pairs induced by the Lie isomorphism. -/
def restrictLieAlongRangeIso : (J) ≅ (T) ⋙ (E).functor := by
  let θ : (T) ≅ (J) ⋙ (E).inverse :=
    NatIso.ofComponents (restrictLieRangeObjIso j hj ji ja hA) (by
      intro X Y f
      exact hom_ext rfl)
  exact (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (E).counitIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ.symm (E).functor

include hj hA in
/-- Restriction along an injective Lie map of pairs preserves injective
modules, by relative Poincaré–Birkhoff–Witt for its range. -/
theorem restrictLieAlong_preservesInjectiveObjects
    (hG : EnvelopingCoaction.PreservesBracket G.adjoint)
    (dg : ∀ D x, LinearMap.tensorComponent (tangentFunctional A D) (G.adjoint.coact x) =
      ⁅G.inclusion D, x⁆) : (J).PreservesInjectiveObjects := by
  letI : (T).PreservesInjectiveObjects := restrictLie_preservesInjectiveObjects j.range G
    (lieRangePair j hj L) hG (lieRangePair_adjoint j hj ja) (lieRangePair_inclusion j hj ji) dg
  letI : (E).functor.IsEquivalence := inferInstance
  constructor
  intro X hX
  exact Injective.of_iso ((restrictLieAlongRangeIso j hj hA ji ja).app X).symm
    ((T ⋙ (E).functor).injective_obj_of_injective hX)

variable (r : GKCoordinates.CompactRestriction G G₀) (s : GKCoordinates.CompactRestriction L L₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hG : EnvelopingCoaction.PreservesBracket G.adjoint)
  (hG₀ : EnvelopingCoaction.PreservesBracket G₀.adjoint)
  (hL : EnvelopingCoaction.PreservesBracket L.adjoint)
  (dg : ∀ D x, LinearMap.tensorComponent (tangentFunctional A D) (G.adjoint.coact x) = ⁅G.inclusion D, x⁆)
  (dg₀ : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (G₀.adjoint.coact x) = ⁅G₀.inclusion D, x⁆)

local notation "sR" => lieRangeCompactRestriction j hj s
local notation "ΓG" => zuckermanFunctor (Q := G₀) hG r.coordinate.toCoalgHom.toLinearMap
local notation "ΓL" => zuckermanFunctor (Q := L₀) hL s.coordinate.toCoalgHom.toLinearMap

open private rangeEquivalence_coaction from ClassicalFPP.LieRangePair

private theorem rangeInverse_atPoint (V : Representations.{u} L) (p : A →ₐ[ℂ] ℂ) (v : V.V) :
    atPoint p ((E).inverse.obj V).coaction v = atPoint p V.coaction v := by
  rw [rangeEquivalence_coaction j hj (P₀ := L) hA V]
  exact SectionFour.pairCoordinate_corestrict_atPoint (BialgHom.id ℂ A) V.coaction p v

set_option maxHeartbeats 950000 in
private def rangeRestrictionIsoApp (X : Representations.{u} L) :
    restrictCompact sR ((E).inverse.obj X) ≅ (E₀).inverse.obj (restrictCompact s X) := by
  refine isoOfLinearEquiv (X := restrictCompact sR ((E).inverse.obj X))
    (Y := (E₀).inverse.obj (restrictCompact s X)) (LinearEquiv.refl ℂ X.V)
    ⟨fun _ _ ↦ rfl, ?_⟩
  symm
  apply colinear_of_algebraicPoints hB
  intro p v
  let v' : X.V := v
  change atPoint p (restrictCompact sR ((E).inverse.obj X)).coaction v' =
    atPoint p ((E₀).inverse.obj (restrictCompact s X)).coaction v'
  exact ((restrictCompact_atPoint sR ((E).inverse.obj X) p v').trans
      (rangeInverse_atPoint j hj hA X (p.comp s.coordinate.toAlgHom) v')).trans
    ((rangeInverse_atPoint j hj hB (restrictCompact s X) p v').trans
      (restrictCompact_atPoint s X p v')).symm

private def rangeEquivalence_restrictCompact :
    (E).inverse ⋙ restrictCompactFunctor sR ≅ restrictCompactFunctor s ⋙ (E₀).inverse :=
  NatIso.ofComponents (rangeRestrictionIsoApp j hj hA hB s) (by intro X Y f; exact hom_ext rfl)

/-- The compact-finite functor commutes with restriction along an
injective Lie map, with the original compact restrictions on both pairs. -/
def zuckermanLieRestrictionAlongIso : ΓG ⋙ (J) ≅ (J₀) ⋙ ΓL := by
  let hR : EnvelopingCoaction.PreservesBracket (lieRangePair j hj L).adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective _ _ hG j.range.incl Subtype.val_injective
      (lieRangePair_adjoint j hj ja)
  let a := ((E).symm.toAdjunction).comp (restrictCompactZuckermanAdjunction sR hR)
  let b := (restrictCompactZuckermanAdjunction s hL).comp (E₀).symm.toAdjunction
  let τ := (a.ofNatIsoLeft (rangeEquivalence_restrictCompact j hj hA hB s)).rightAdjointUniq b
  let σ := zuckermanLieRestrictionIso j.range r sR hrs hB hG hG₀
    (lieRangePair_adjoint j hj ja) (lieRangePair_adjoint j hj ja₀)
    (lieRangePair_inclusion j hj ji) (lieRangePair_inclusion j hj ji₀) dg dg₀ hR
  exact Functor.isoWhiskerLeft _ (restrictLieAlongRangeIso j hj hA ji ja) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight σ (E).functor ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ τ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictLieAlongRangeIso j hj hB ji₀ ja₀).symm _

end ClassicalFPP.RationalInduction
