import SharedGK.Modules.Basic
import SharedGK.LieInduction.LieExact
import SharedGK.CompactFunctors.CompactRestriction
import ClassicalFPP.RightDerivedProjection

/-! Change of the compact factor commutes with restriction of the Lie algebra. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)
  {U : LieSubalgebra ℂ g} (h : H.Stable U) (j : J.Stable U)

/-- Restrict a homomorphism of compact factors to a common stable subalgebra. -/
def subpair : j.pair.CompactMap h.pair where
  hom := r.hom
  coordinate := r.coordinate
  tangent := r.tangent
  pullback := r.pullback
  differential := r.differential
  embedding := by
    apply LieHom.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun r.embedding x)
  adjoint l := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (r.adjoint l) x)

local notation "s" => r.subpair h j
local notation "V" => CompactMap.restrict (r.subpair h j)
local notation "R" => r.restrict

/-- From the smaller compact group the map to the restricted induced object is
characterized by the identity on the inducing subspace. -/
def extendGenerators (Z : GK.{0} h.pair) :
    j.inducedSpace ((V).obj Z) ⟶ (R).obj (h.inducedSpace Z) :=
  (j.inductionHom ((V).obj Z) ((R).obj (h.inducedSpace Z))).symm
    ((V).map (h.generator Z))

theorem extendGenerators_linear (Z : GK.{0} h.pair) :
    GK.linear (r.extendGenerators h j Z) =
      (LinearMap.id : Module.End ℂ (compactLieInducedModule U Z.lieAction)) := by
  apply induced_eq_id Z.lieAction
  · exact fun X v ↦ GK.lie (r.extendGenerators h j Z) X v
  · intro v
    have e := (j.inductionHom ((V).obj Z) ((R).obj (h.inducedSpace Z))).apply_symm_apply
      ((V).map (h.generator Z))
    exact LinearMap.congr_fun
      (congrArg (fun f : (V).obj Z ⟶ j.restrict.obj ((R).obj (h.inducedSpace Z)) ↦
        GK.linear f) e) v

def changeInductionObj (Z : GK.{0} h.pair) :
    j.inducedSpace ((V).obj Z) ≅ (R).obj (h.inducedSpace Z) := by
  refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ (compactLieInducedModule U Z.lieAction))
    ?_ (fun _ _ ↦ rfl)
  intro l v
  have he := GK.group (r.extendGenerators h j Z) l v
  rw [r.extendGenerators_linear h j Z] at he
  exact he

/-- The isomorphism on the two induced modules is the identity on the balanced quotient. -/
def changeInduction : h.induce ⋙ R ≅ V ⋙ j.induce := by
  refine Iso.symm (NatIso.ofComponents (r.changeInductionObj h j) ?_)
  intro Z W f
  apply j.pairInduced_hom_ext ((V).obj Z) ((R).obj (h.inducedSpace W))
  intro v
  exact (j.induce_generator ((V).map f) v).trans (h.induce_generator f v).symm

/-- Restriction to a stable Lie algebra commutes with the Zuckerman functor. -/
def changeZuckerman : r.zuckerman ⋙ h.restrict ≅ j.restrict ⋙ (s).zuckerman :=
  Adjunction.rightAdjointUniq
    ((h.inductionAdjunction.comp r.zuckermanAdjunction).ofNatIsoLeft (r.changeInduction h j))
    ((s).zuckermanAdjunction.comp j.inductionAdjunction)

/-- The compact restriction comparison in all right derived degrees. -/
def changeRightZuckerman (n : ℕ) :
    r.rightZuckerman n ⋙ h.restrict ≅ j.restrict ⋙ (s).rightZuckerman n := by
  let _ := h.exact_restriction
  let _ := j.exact_restriction
  let _ := j.restriction_preservesInjectives
  exact ClassicalFPP.RightDerived.projectionIso r.zuckerman h.restrict j.restrict
    (r.changeZuckerman h j) n

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
