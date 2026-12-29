import SharedGK.Modules.Basic
import SharedGK.HermitianForms.IsoIsotypic
import SharedGK.FullParabolic.FullLeft

/-! The full parabolic in Theorem 2.3. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups

namespace ClassicalFPP
open ABPTV
variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

/-- Identification of a full-parabolic functor with the identity, including
its action on every compact type and the two indices of each restricted form. -/
def ABPTV.FullLayer (F : GK.{0} P ⥤ GK.{0} P) : Prop :=
  ∃ e : F ≅ 𝟭 _, ∀ (Y : GK.{0} P)
    (T : Type) [AddCommGroup T] [Module ℂ T] (τ : Representation ℂ K T),
    let i := GK.linear (e.hom.app Y)
    (isotypic τ (F.obj Y).compactAction).map i = isotypic τ Y.compactAction ∧
    ∀ h : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ,
      inertia ((h.comp i).compl₂ i) (isotypic τ (F.obj Y).compactAction) =
        inertia h (isotypic τ Y.compactAction)

theorem ABPTV.fullLayer_of_iso {F : GK.{0} P ⥤ GK.{0} P} (e : F ≅ 𝟭 _) : FullLayer F :=
  ⟨e, fun Y _ _ _ τ ↦ ⟨map_isotypic_eq τ (e.app Y), isotypic_inertia τ (e.app Y)⟩⟩

/-- For the whole pair the nilradical is zero. Both degree-zero
inductions identify the full isotypic spaces and preserve the positive
and negative indices of the forms on them. -/
theorem theorem23_identity (H : HarishChandraPair K g) :
    FullLayer (H.fullStable.restrict ⋙
      (HarishChandraPair.CompactMap.identity H).rightCohomologicalInduction H.fullProjection 0) ∧
    FullLayer (H.fullStable.restrict ⋙
      (HarishChandraPair.CompactMap.identity H).leftCohomologicalInduction
        (HarishChandraPair.FullParabolic.opposed H) 0) :=
  ⟨fullLayer_of_iso (HarishChandraPair.FullParabolic.inductionIso H),
    fullLayer_of_iso (HarishChandraPair.FullParabolic.leftInductionIso H)⟩

end ClassicalFPP
