import SharedGK.Modules.Basic
import SharedGK.LieInduction.GeneratorExtension

/-! Characterization of a comparison from induction to coinduction by evaluation. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair.Stable

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {U V : LieSubalgebra ℂ g}
  (p : H.Stable U) (q : H.Stable V) (hs : U.toSubmodule ⊔ V.toSubmodule = ⊤)
  (Z : GK.{0} q.pair)

local notation "M" => Functor.obj p.restrict (q.inducedSpace Z)
local notation "j" => compactLieInducedGenerator V Z.lieAction


variable (Y : GK.{0} p.pair) (w : Z.V →ₗ[ℂ] Y.V)
local notation "I" => q.inducedSpace Z
local notation "C" => p.coinduce.obj Y

include hs in
/-- Two morphisms to coinduction agree if evaluation gives the same value
on the inducing generators and the two subalgebras span the ambient algebra. -/
theorem coinduction_ext {f g : I ⟶ C}
    (he : ∀ v, GK.linear (p.coinductionAdjunction.counit.app Y)
        (GK.linear f (j v)) = GK.linear (p.coinductionAdjunction.counit.app Y)
        (GK.linear g (j v))) : f = g := by
  apply (p.coinductionAdjunction.homEquiv I Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  apply GK.hom_ext
  exact p.induction_restrict_ext q hs Z (fun x ↦ Y.lieAction x)
    (GK.lie _) (GK.lie _) he

include hs in
/-- An extension on the level of Lie modules, equivariant on generators,
determines a canonical comparison of the two rational adjoints. -/
theorem exists_coinduction_morphism
    (hw : ∀ k v, w (Z.compactAction k v) = Y.compactAction k (w v))
    (ev : ∃ f : (M).V →ₗ[ℂ] Y.V,
      (∀ x v, f ((M).lieAction x v) = Y.lieAction x (f v)) ∧ ∀ v, f (j v) = w v) :
    ∃ f : I ⟶ C, ∀ v,
      GK.linear (p.coinductionAdjunction.counit.app Y) (GK.linear f (j v)) = w v := by
  obtain ⟨f, hf, _⟩ := p.existsUnique_on_generators q hs Z Y w hw ev
  refine ⟨p.coinductionAdjunction.homEquiv I Y f, fun v ↦ ?_⟩
  have he := (p.coinductionAdjunction.homEquiv I Y).symm_apply_apply f
  rw [Adjunction.homEquiv_counit] at he
  exact (congrArg (fun t : M ⟶ Y ↦ GK.linear t (j v)) he).trans (hf v)

end Langlands.RealCoveringGroups.HarishChandraPair.Stable
