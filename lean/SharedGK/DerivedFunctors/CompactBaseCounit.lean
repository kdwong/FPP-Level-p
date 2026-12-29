import SharedGK.Modules.Basic
import SharedGK.DerivedFunctors.CompactBaseChange

/-! Compatibility of the change-of-subalgebra isomorphism with evaluation. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)
  {U : LieSubalgebra ℂ g} (h : H.Stable U) (j : J.Stable U)

local notation "s" => r.subpair h j
local notation "V" => CompactMap.restrict (r.subpair h j)
local notation "R" => r.restrict

private theorem extend_generator {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {H : HarishChandraPair K g} {U : LieSubalgebra ℂ g}
    (h : H.Stable U) (X : GK.{0} h.pair) (Y : GK.{0} H)
    (f : X ⟶ h.restrict.obj Y) (v : X.V) :
    GK.linear ((h.inductionAdjunction.homEquiv X Y).symm f)
        (compactLieInducedGenerator U X.lieAction v) = GK.linear f v := by
  have eq : h.inductionAdjunction.homEquiv = h.inductionHom := by
    dsimp only [HarishChandraPair.Stable.inductionAdjunction, Adjunction.adjunctionOfEquivLeft]
    exact Adjunction.mkOfHomEquiv_homEquiv _
  rw [eq]
  exact congrArg (fun k : X ⟶ h.restrict.obj Y ↦ GK.linear k v)
    ((h.inductionHom X Y).apply_symm_apply f)

set_option maxHeartbeats 450000 in
/-- The compact comparison carries the evaluation map to the ambient evaluation map. -/
theorem changeZuckerman_counit (Y : GK.{0} J) (v : (r.zuckerman.obj Y).V) :
    GK.linear ((s).zuckermanAdjunction.counit.app (j.restrict.obj Y))
        (GK.linear ((r.changeZuckerman h j).hom.app Y) v) =
      GK.linear (r.zuckermanAdjunction.counit.app Y) v := by
  let X := h.restrict.obj (r.zuckerman.obj Y)
  let Z := (V).obj X
  let e := r.changeInduction h j
  let A := (h.inductionAdjunction.comp r.zuckermanAdjunction).ofNatIsoLeft e
  let B := (s).zuckermanAdjunction.comp j.inductionAdjunction
  let θ := (r.changeZuckerman h j).hom.app Y
  let f := ((s).zuckermanAdjunction.homEquiv X (j.restrict.obj Y)).symm θ
  let g := (h.inductionAdjunction.homEquiv X (r.zuckerman.obj Y)).symm (𝟙 X)
  have hc := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app A B Y
  rw [← Adjunction.homEquiv_symm_id A Y] at hc
  dsimp only [A, B] at hc
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv] at hc
  have h0 : (j.inductionAdjunction.homEquiv Z Y).symm f =
      e.inv.app X ≫ (r.zuckermanAdjunction.homEquiv (h.induce.obj X) Y).symm g := hc
  have hε : (r.zuckermanAdjunction.homEquiv (h.induce.obj X) Y).symm g =
      (R).map g ≫ r.zuckermanAdjunction.counit.app Y :=
    r.zuckermanAdjunction.homEquiv_counit _ _ _
  rw [hε] at h0
  have hv := congrArg (fun k : j.induce.obj Z ⟶ Y ↦
    GK.linear k (compactLieInducedGenerator U Z.lieAction v)) h0
  exact (extend_generator j Z Y f v).symm.trans
    (hv.trans (congrArg (GK.linear (r.zuckermanAdjunction.counit.app Y))
      (extend_generator h X (r.zuckerman.obj Y) (𝟙 X) v)))

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
