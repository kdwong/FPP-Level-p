import SharedGK.Modules.Basic
import SharedGK.LieInduction.LieExact

/-! Induction for the intersection of two stable Lie subalgebras. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair.Stable

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {U V : LieSubalgebra ℂ g}
  (h : H.Stable U) (q : H.Stable V)

attribute [local instance 100] LieRing.ofAssociativeRing

include q in
/-- The Lie subalgebra of $U$ cut out by membership in $V$. -/
theorem intersection : h.pair.Stable (V.comap U.incl) where
  contains := fun Y ↦ q.contains Y
  invariant := fun k x hx ↦ q.invariant k x.val hx

def toSecond (U V : LieSubalgebra ℂ g) : V.comap U.incl →ₗ⁅ℂ⁆ V where
  toFun x := ⟨x.val.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

local notation "a" => intersection h q
local notation "J" => V.comap U.incl

/-- Restriction from $V$ to the intersection inside $U$. -/
abbrev alongIntersection : GK.{0} q.pair ⥤ GK.{0} (a).pair :=
  GK.pullback (MonoidHom.id K) (toSecond U V) (fun X ↦
    ⟨X.isGK.1, fun k u ↦ X.isGK.2.1 k (toSecond U V u), fun Y ↦ X.isGK.2.2 Y⟩)

variable (W : GK.{0} q.pair)
local notation "W₀" => Functor.obj (alongIntersection h q) W

/-- The natural map to restricted induction, extending the inducing vectors. -/
def intersectionInductionMap :
    (a).inducedSpace W₀ ⟶ h.restrict.obj (q.inducedSpace W) :=
  ((a).inductionHom W₀ (h.restrict.obj (q.inducedSpace W))).symm
    ((alongIntersection h q).map (q.generator W))

theorem intersectionInductionMap_generator (v : W.V) :
    GK.linear (intersectionInductionMap h q W)
        (compactLieInducedGenerator J (W₀).lieAction v) =
      compactLieInducedGenerator V W.lieAction v := by
  have e := ((a).inductionHom W₀ (h.restrict.obj (q.inducedSpace W))).apply_symm_apply
    ((alongIntersection h q).map (q.generator W))
  exact congrArg (fun f : W₀ ⟶ (a).restrict.obj (h.restrict.obj (q.inducedSpace W)) ↦
    GK.linear f v) e

end Langlands.RealCoveringGroups.HarishChandraPair.Stable
