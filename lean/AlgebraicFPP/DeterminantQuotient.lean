import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.DirectTwist
import ClassicalFPP.SectionNineTwist

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups CategoryTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 410000
set_option maxRecDepth 2600
namespace ClassicalFPP.SectionNine
open ABPTV
variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {Q : HarishChandraPair K g}

/-- A determinant self-equivalence gives an epimorphism onto the
same module from the twist of any module admitting it as a quotient. -/
theorem determinant_quotient {Z S : GK.{0} Q} (p : S ⟶ Z) (hp : Epi p)
    (d : K →* ℂ) (χ : PairCharacter (standard Q)) (hχ : χ.differential = 0)
    (hd : ∀ k, Q.group.point k χ.value.val = d k)
    (T : Twisted d Z.compactAction Z.compactAction)
    (ht : ∀ x v, T.e (Z.lieAction x v) = Z.lieAction x (T.e v)) :
    ∃ q : GK.twisted χ S ⟶ Z, Epi q := by
  have e : Z ≅ GK.twisted χ Z := by
    refine GK.isoOfLinearEquiv T.e ?_ ?_
    · intro k v
      exact (T.relation k v).trans ((GK.twisted_compactAction χ Z k (T.e v)).trans
        (congrArg (fun t : ℂ ↦ t • Z.compactAction k (T.e v)) (hd k))).symm
    · intro x v
      change T.e (Z.lieAction x v) = (GK.twisted χ Z).lieAction x (T.e v)
      rw [GK.twisted_lieAction,hχ]
      simpa using ht x v
  let F := (GK.twistEquivalence χ).functor
  letI : Epi p := hp
  haveI : Epi (F.map p) := inferInstance
  refine ⟨F.map p ≫ e.inv,?_⟩
  infer_instance

end ClassicalFPP.SectionNine
