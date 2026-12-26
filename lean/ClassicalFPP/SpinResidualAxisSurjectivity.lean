import ClassicalFPP.SpinResidualAxisAction
import ClassicalFPP.SpinResidualActionTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CliffordAlgebra Module Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X] [Nontrivial X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
  (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
  (ho : Odd (Fintype.card I)) (i₀ : I)

/-- The restricted even Clifford action is the original residual Spin action on the original fibre. -/
theorem residualAxisEvenAction_representation (ε : ℂ)
    (g : compactSpin ↥(({i₀} : Finset I)ᶜ)) :
    realSpinRepresentationOfClifford (fun _ : ↥(({i₀} : Finset I)ᶜ) ↦ (-1 : ℝ))
        (residualAxisEvenAction F hF ho i₀ ε) g =
      (axisSubrepresentation F i₀ ε).toRepresentation (residualCoordinateSpinEquiv i₀ g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change fullRepresentation (residualCoordinateAction F i₀) g x.val =
    fullRepresentation F (residualInclusion i₀ (residualCoordinateSpinEquiv i₀ g)) x.val
  exact LinearMap.congr_fun (fullRepresentation_residualCoordinateAction F i₀ g) x.val

/-- Every endomorphism of either original axis eigenspace is an even residual Clifford operator. -/
theorem residualAxisEvenAction_surjective (ε : ℂ) (hε : ε * ε = 1) :
    Function.Surjective (residualAxisEvenAction F hF ho i₀ ε) := by
  apply (LinearMap.range_eq_top (f := (residualAxisEvenAction F hF ho i₀ ε).toLinearMap)).mp
  apply top_unique
  rw [← axisSubrepresentation_span F i₀ hF ε hε]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, rfl⟩ := (residualCoordinateSpinEquiv i₀).surjective g
  exact ⟨realSpinToComplexEvenClifford (fun _ : ↥(({i₀} : Finset I)ᶜ) ↦ (-1 : ℝ)) k,
    residualAxisEvenAction_representation F hF ho i₀ ε k⟩

end ClassicalFPP.SpinClifford
