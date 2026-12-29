import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.InverseCharacter
import SharedGK.CharacterTwists.Twist
import SharedGK.CompactFunctors.CompactRestriction
import ClassicalFPP.RightDerivedProjection

/-! Equivariant character twists and derived Zuckerman functors. -/

noncomputable section
open CategoryTheory ClassicalFPP ClassicalFPP.ABPTV Langlands.RealCoveringGroups
open Langlands.HarishChandra

namespace Langlands.HarishChandra.GK

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} (χ ψ : PairCharacter (standard H))

private def cancelTwists
    (hc : χ.value.val * ψ.value.val = 1)
    (hd : ∀ z, χ.differential z + ψ.differential z = 0) :
    twist.{0} χ ⋙ twist ψ ≅ 𝟭 (GK.{0} H) := by
  refine NatIso.ofComponents (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ?_ ?_)
    (fun _ ↦ GK.hom_ext rfl)
  · intro k v
    change (twisted ψ (twisted χ X)).compactAction k v = X.compactAction k v
    refine (twisted_compactAction ψ (twisted χ X) k v).trans ?_
    change X.V at v
    refine (congrArg (fun w : X.V ↦ H.group.point k ψ.value.val • w)
      (twisted_compactAction χ X k v)).trans ?_
    rw [smul_smul, mul_comm, ← map_mul, hc, map_one, one_smul]
  · intro z v
    change (twisted ψ (twisted χ X)).lieAction z v = X.lieAction z v
    refine (twisted_lieAction ψ (twisted χ X) z v).trans ?_
    change X.V at v
    refine (congrArg (fun w : X.V ↦ w + ψ.differential z • v)
      (twisted_lieAction χ X z v)).trans ?_
    rw [add_assoc, ← add_smul, hd, zero_smul, add_zero]

/-- Twisting is an exact equivalence with inverse twist by the inverse character. -/
def twistEquivalence : GK.{0} H ≌ GK.{0} H where
  functor := twist χ
  inverse := twist (inversePairCharacter χ)
  unitIso := (cancelTwists χ (inversePairCharacter χ)
    χ.value.isGroupLikeElem_val.mul_antipode_cancel (fun _ ↦ add_neg_cancel _)).symm
  counitIso := cancelTwists (inversePairCharacter χ) χ
    ((mul_comm _ _).trans χ.value.isGroupLikeElem_val.mul_antipode_cancel)
    (fun _ ↦ neg_add_cancel _)
  functor_unitIso_comp _ := hom_ext rfl

end Langlands.HarishChandra.GK

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)
  (χ : PairCharacter (standard H)) (ψ : PairCharacter (standard J))
  (hc : r.coordinate χ.value.val = ψ.value.val) (hd : ∀ z, χ.differential z = ψ.differential z)

include hc hd in
/-- Compatibility of the two characters on the subgroup identifies the twists
of the two restriction functors. -/
def restrictionTwistIso :
    GK.twist.{0} χ ⋙ r.restrict ≅ r.restrict ⋙ GK.twist ψ := by
  refine NatIso.ofComponents (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ?_ ?_)
    (fun _ ↦ GK.hom_ext rfl)
  · intro l v
    refine (GK.twisted_compactAction χ X (r.hom l) v).trans ?_
    refine Eq.trans ?_ (GK.twisted_compactAction ψ (r.restrict.obj X) l v).symm
    have e : H.group.point (r.hom l) χ.value.val = J.group.point l ψ.value.val := by
      rw [← r.pullback, AlgHom.comp_apply]
      exact congrArg (J.group.point l) hc
    exact congrArg (fun a : ℂ ↦ a • X.compactAction (r.hom l) v) e
  · intro z v
    change X.V at v
    refine (GK.twisted_lieAction χ X z v).trans ?_
    refine Eq.trans ?_ (GK.twisted_lieAction ψ (r.restrict.obj X) z v).symm
    exact congrArg (fun a : ℂ ↦ X.lieAction z v + a • v) (hd z)

include hc hd in
private def inverseTwistIso :
    GK.twist.{0} (inversePairCharacter χ) ⋙ r.restrict ≅
      r.restrict ⋙ GK.twist (inversePairCharacter ψ) := by
  apply r.restrictionTwistIso
  · let x := (inversePairCharacter χ).value.val
    let y := (inversePairCharacter ψ).value.val
    have he : ψ.value.val * r.coordinate x = 1 := by
      rw [← hc, ← map_mul]
      exact (congrArg r.coordinate χ.value.isGroupLikeElem_val.mul_antipode_cancel).trans
        (map_one _)
    have he' : y * ψ.value.val = 1 :=
      (mul_comm _ _).trans ψ.value.isGroupLikeElem_val.mul_antipode_cancel
    exact (one_mul (r.coordinate x)).symm.trans
      ((congrArg (· * r.coordinate x) he'.symm).trans
        ((mul_assoc _ _ _).trans ((congrArg (y * ·) he).trans (mul_one _))))
  · intro z
    exact congrArg Neg.neg (hd z)

include hc hd in
def zuckermanTwistIso : r.zuckerman ⋙ GK.twist χ ≅ GK.twist ψ ⋙ r.zuckerman :=
  Adjunction.rightAdjointUniq
    (((GK.twistEquivalence χ).symm.toAdjunction.comp r.zuckermanAdjunction).ofNatIsoLeft
      (r.inverseTwistIso χ ψ hc hd))
    (r.zuckermanAdjunction.comp (GK.twistEquivalence ψ).symm.toAdjunction)

include hc hd in
/-- The same identification in every right derived degree. -/
def rightZuckermanTwistIso (n : ℕ) :
    r.rightZuckerman n ⋙ GK.twist χ ≅ GK.twist ψ ⋙ r.rightZuckerman n := by
  letI : (GK.twist.{0} χ).IsEquivalence := inferInstanceAs (GK.twistEquivalence χ).functor.IsEquivalence
  letI : (GK.twist.{0} ψ).IsEquivalence := inferInstanceAs (GK.twistEquivalence ψ).functor.IsEquivalence
  letI : (GK.twist.{0} χ).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI : (GK.twist.{0} ψ).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact RightDerived.projectionIso r.zuckerman (GK.twist χ) (GK.twist ψ)
    (r.zuckermanTwistIso χ ψ hc hd) n

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
