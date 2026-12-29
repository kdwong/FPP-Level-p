import SharedGK.Modules.Basic
import SharedGK.LieInduction.Lie
import ClassicalFPP.OrdinaryRationalGenerators

/-! Extension from the generating space in Lie induction. -/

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

include hs

/-- If $U+V=\mathfrak g$, the inducing vectors for $V$ generate under $U$. -/
theorem induction_restrict_ext {T : Type} [AddCommGroup T] [Module ℂ T]
    (a : U → Module.End ℂ T) {f g : (M).V →ₗ[ℂ] T}
    (hf : ∀ x v, f ((M).lieAction x v) = a x (f v))
    (hg : ∀ x v, g ((M).lieAction x v) = a x (g v))
    (hj : ∀ v, f (j v) = g (j v)) : f = g := by
  have e := ClassicalFPP.OrdinaryInduction.compactLieInduced_parabolic_generates U V
    hs Z.lieAction (LinearMap.ker (f - g))
    (fun v ↦ LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hj v))) (by
      intro x v hv
      have hfg : f v = g v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      apply LinearMap.mem_ker.mpr
      exact sub_eq_zero.mpr ((hf x v).trans ((congrArg (a x) hfg).trans (hg x v).symm)))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp e)

/-- A Lie intertwiner is a morphism of joint representations if it is equivariant
on the inducing vectors. Its values on these vectors determine it uniquely. -/
theorem existsUnique_on_generators (Y : GK.{0} p.pair) (w : Z.V →ₗ[ℂ] Y.V)
    (hw : ∀ k v, w (Z.compactAction k v) = Y.compactAction k (w v))
    (ev : ∃ f : (M).V →ₗ[ℂ] Y.V,
      (∀ x v, f ((M).lieAction x v) = Y.lieAction x (f v)) ∧ ∀ v, f (j v) = w v) :
    ∃! f : M ⟶ Y, ∀ v, GK.linear f (j v) = w v := by
  obtain ⟨f, hf, hj⟩ := ev
  have hK (k : K) :
      f.comp ((M).compactAction k) = (Y.compactAction k).comp f := by
    apply p.induction_restrict_ext q hs Z (fun x ↦ Y.lieAction (p.adjoint k x))
    · intro x v
      rw [LinearMap.comp_apply, (M).isGK.2.1, hf]
      rfl
    · intro x v
      rw [LinearMap.comp_apply, hf]
      exact Y.isGK.2.1 k x _
    · intro v
      have hjk : (M).compactAction k (j v) = j (Z.compactAction k v) :=
        (GK.group (q.generator Z) k v).symm
      exact (congrArg f hjk).trans ((hj _).trans ((hw k v).trans
        (congrArg (Y.compactAction k) (hj v).symm)))
  refine ⟨GK.ofLinear f (fun k v ↦ LinearMap.congr_fun (hK k) v) hf, hj, ?_⟩
  intro g hg
  exact GK.hom_ext (p.induction_restrict_ext q hs Z (fun x ↦ Y.lieAction x)
    (GK.lie g) hf (fun v ↦ (hg v).trans (hj v).symm))

end Langlands.RealCoveringGroups.HarishChandraPair.Stable
