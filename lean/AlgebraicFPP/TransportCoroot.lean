import SharedGK.Modules.Basic
import AlgebraicFPP.TransportPositiveCartan
import ClassicalFPP.CartanRootHalfSumTransport

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [LieRing h] [LieAlgebra ℂ h] [FiniteDimensional ℂ h] [IsKilling ℂ h]

namespace CartanTransport
variable {D : LieSubalgebra ℂ g} {J : LieSubalgebra ℂ h} (t : CartanTransport D J)
  [D.IsCartanSubalgebra] [J.IsCartanSubalgebra]

open private Langlands.RootData.transported_cartan_root
  from LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots

/-- The coroot of a transported root is the image of its coroot. -/
theorem roots_coroot (α : D.root) :
    (IsKilling.rootSystem J).coroot (t.roots α) = t.e ((IsKilling.rootSystem D).coroot α) := by
  obtain ⟨β,hβ,hcor⟩ := Langlands.RootData.transported_cartan_root D J t.F t.subalgebra_map α
  have eq : β = t.roots α := by
    apply Subtype.ext
    apply Weight.ext
    intro H
    obtain ⟨X,rfl⟩ := t.e.surjective H
    have he : t.e X = t.F.ofSubalgebras D J t.subalgebra_map X :=
      Subtype.ext (t.eq X)
    change β.val (t.e X) = (t.roots α).val (t.e X)
    rw [t.roots_eval, he, hβ]
  subst β
  exact Subtype.ext (hcor.trans (t.eq _).symm)

abbrev dualEquiv : Module.Dual ℂ D ≃ₗ[ℂ] Module.Dual ℂ J :=
  t.e.symm.toLinearEquiv.dualMap

theorem dualEquiv_apply (x : Module.Dual ℂ D) (H : D) :
    t.dualEquiv x (t.e H) = x H := congrArg x (t.e.symm_apply_apply H)

theorem roots_dual (α : D.root) :
    (IsKilling.rootSystem J).root (t.roots α) =
      t.dualEquiv ((IsKilling.rootSystem D).root α) := by
  apply LinearMap.ext
  intro H
  exact t.root_apply α H

theorem halfSum (s : D.root → Prop) (u : J.root → Prop)
    (hs : ∀ α, s α ↔ u (t.roots α)) :
    t.dualEquiv (SectionSix.cartanRootHalfSum D s) = SectionSix.cartanRootHalfSum J u := by
  rw [show s = fun α ↦ u (t.roots α) from funext fun α ↦ propext (hs α)]
  exact cartanRootHalfSum_weightEquiv D J t.dualEquiv t.roots (fun α ↦ t.roots_dual α) u

end CartanTransport
end ClassicalFPP
