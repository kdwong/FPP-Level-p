import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.DirectTwist
import AlgebraicFPP.ReflectionHC
import AlgebraicFPP.ReflectionCharacter
import ClassicalFPP.SectionNineTwist

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]
namespace ReflectionPair
variable {A g l : Type} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {Q : HarishChandraPair J l}
  (C : ReflectionPair R.pair Q) (X : HC.{0} R.pair)

open SectionNine
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ J U} {τ : Representation ℂ J V}

/-- The other choice of extension reverses the determinant character.
The map to the restricted module is unchanged. -/
theorem change_sign (Z : HC.{0} Q) (hZ : Simple Z)
    (f : Representation.IntertwiningMap (Z.obj.compactAction.comp C.i) X.obj.compactAction)
    (hl : ∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (C.p x) (f v))
    (he : Function.Bijective f ∨
      Function.Bijective fun v ↦ (f v,f (Z.obj.compactAction C.cosets.r v)))
    (t : Twisted C.cosets.det π τ) (ho : Z.obj.toJointRepresentation.ContainsType τ) :
    ∃ (Y : HC.{0} Q) (b : Representation.IntertwiningMap
        (Y.obj.compactAction.comp C.i) X.obj.compactAction),
      Simple Y ∧ (∀ x v, b (Y.obj.lieAction x v) = X.obj.lieAction (C.p x) (b v)) ∧
      (Function.Bijective b ∨
        Function.Bijective fun v ↦ (b v,b (Y.obj.compactAction C.cosets.r v))) ∧
      Y.obj.toJointRepresentation.ContainsType π := by
  obtain ⟨χ,hχ,hk⟩ := C.sign_character
  let T := GK.twisted χ Z.obj
  have hs : Simple T := (simple_obj_iff (GK.twistEquivalence χ).functor Z.obj).mpr
    ((HC.simple_iff Z).mp hZ)
  have ht (k : J) (v : Z.obj.V) : T.compactAction k v =
      C.cosets.det k • Z.obj.compactAction k v := by
    rw [show T.compactAction k v = _ from GK.twisted_compactAction χ Z.obj k v,hk]
  let b : Representation.IntertwiningMap (T.compactAction.comp C.i) X.obj.compactAction :=
    ⟨f.toLinearMap,fun k ↦ LinearMap.ext fun v ↦ by
      change f (T.compactAction (C.i k) v) = X.obj.compactAction k (f v)
      rw [ht,C.cosets.positive,one_smul]
      exact LinearMap.congr_fun (f.isIntertwining' k) v⟩
  have he' : Function.Bijective b ∨
      Function.Bijective fun v ↦ (b v,b (T.compactAction C.cosets.r v)) := by
    rcases he with h|h
    · exact Or.inl h
    right
    have hn (v : T.V) : b (T.compactAction C.cosets.r v) =
        -f (Z.obj.compactAction C.cosets.r v) := by
      rw [ht,C.cosets.negative,neg_one_smul,map_neg]
      rfl
    constructor
    · intro v w hv
      apply h.1
      have h₁ := congrArg Prod.fst hv
      refine Prod.ext h₁ ?_
      have eq : b (T.compactAction C.cosets.r v) = b (T.compactAction C.cosets.r w) :=
        congrArg Prod.snd hv
      rwa [hn,hn,neg_inj] at eq
    · rintro ⟨v,w⟩
      obtain ⟨z,hz⟩ := h.2 (v,-w)
      have h₁ := congrArg Prod.fst hz
      refine ⟨z,Prod.ext h₁ ?_⟩
      exact (hn z).trans ((congrArg Neg.neg (congrArg Prod.snd hz)).trans (neg_neg w))
  have hi : Function.Injective fun v ↦ (b v,b (T.compactAction C.cosets.r v)) := by
    rcases he' with h|h
    · exact fun _ _ e ↦ h.1 (congrArg Prod.fst e)
    · exact h.1
  have hm := finite (P := P) (R := R) C X T b hi
  have hhc := (isHarishChandraModule_iff_of_simple Q _ _ ((GK.simple_iff T).mp hs)).mpr
    ⟨T.isGK,hm⟩
  let Y : HC.{0} Q := ⟨T,T.isHC_iff.mpr hhc⟩
  refine ⟨Y,b,(HC.simple_iff Y).mpr hs,?_,he',?_⟩
  · intro x v
    change f ((GK.twisted χ Z.obj).lieAction x v) = X.obj.lieAction (C.p x) (f v)
    rw [GK.twisted_lieAction,hχ]
    simpa using hl x v
  obtain ⟨a,ha⟩ := ho
  let d : Representation.IntertwiningMap π T.compactAction :=
    ⟨a.toLinearMap.comp t.e.toLinearMap,fun k ↦ LinearMap.ext fun v ↦ by
      change a (t.e (π k v)) = T.compactAction k (a (t.e v))
      rw [t.relation,map_smul,ht]
      exact congrArg (C.cosets.det k • ·) (LinearMap.congr_fun (a.isIntertwining' k) (t.e v))⟩
  refine ⟨d,fun hd ↦ ha ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := t.e.surjective v
  exact LinearMap.congr_fun hd w

end ReflectionPair
end ABPTV
end ClassicalFPP
