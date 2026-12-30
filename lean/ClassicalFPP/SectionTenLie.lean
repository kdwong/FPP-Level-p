import ClassicalFPP.SectionTenComparison

/-! A finite central quotient commutes with rational Lie coinduction. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen

variable {L L' g : Type} [Group L] [Group L'] [LieRing g] [LieAlgebra ℂ g]
  {J : HarishChandraPair L g} {J' : HarishChandraPair L' g}
  {U : LieSubalgebra ℂ g} (q : J'.CompactMap J) (h : J.Stable U) (h' : J'.Stable U)

/-- The covering with the same compact groups and a common stable Lie subalgebra. -/
def onStable : h'.pair.CompactMap h.pair where
  hom := q.hom
  coordinate := q.coordinate
  pullback := q.pullback
  tangent := q.tangent
  embedding := by
    apply LieHom.ext
    intro Y
    apply Subtype.ext
    exact DFunLike.congr_fun q.embedding Y
  differential := q.differential
  adjoint k := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (q.adjoint k) x.val

/-- Inflation followed by restriction of the Lie action. -/
def restrictLie :
    h.restrict ⋙ (onStable q h h').restrict ≅ q.restrict ⋙ h'.restrict :=
  NatIso.ofComponents (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) (fun _ ↦ GK.hom_ext rfl)

namespace CentralQuotient
variable {q} (c : CentralQuotient q)

include c in
theorem stable : CentralQuotient (onStable q h h') :=
  ⟨c.surjective, c.tangent, c.finite, c.central, c.functions⟩

include c in
theorem coinduce_trivial (X : GK.{0} h.pair) :
    TrivialOnKernel q (h'.coinduce.obj ((onStable q h h').restrict.obj X)) := by
  intro y
  let b := c.central_action y
  have he := b.coinduction h' ((onStable q h h').restrict.obj X)
  have hf := ((b.on_subalgebra h').action_eq_id ((onStable q h h').restrict.obj X)).mpr
    (trivial_restrict (onStable q h h') X y)
  apply (b.action_eq_id _).mp
  rw [← he, hf]
  exact h'.coinduce.map_id _

/-- The comparison respects both actions and is natural on morphisms. -/
def coinduction (c : CentralQuotient q) :
    h.coinduce ⋙ q.restrict ≅ (onStable q h h').restrict ⋙ h'.coinduce :=
  right_comparison q.zuckermanAdjunction (onStable q h h').zuckermanAdjunction
    h.coinductionAdjunction h'.coinductionAdjunction c.fullyFaithful
    (c.stable h h').fullyFaithful (restrictLie q h h')
    (fun X ↦ (c.image _).mpr (c.coinduce_trivial h h' X))

end CentralQuotient
end ClassicalFPP.SectionTen
