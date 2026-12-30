import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCompactCost
import AlgebraicFPP.Symplectic.CoordinateCompactType

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace CompactWeightData
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair A h} (D : CompactWeightData Q)
  {H : LieSubalgebra ℂ P.k} [H.IsCartanSubalgebra] (t : CartanTransport D.h H)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "W" => D.transported t hs

variable [P.pairCoordinates.Presentation] [Q.pairCoordinates.Presentation]
  {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (i : Identifies P.pairCoordinates Q.pairCoordinates (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) j)
  (hi : t.F = i.compactLie)

private theorem corestrictSame (τ : CompactType A) :
    corestrictCompactType (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)).toBialgHom.toCoalgHom
      (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)).injective τ = τ := by
  cases τ with
  | mk n c s =>
    have he : corestrictRationalComodule
        (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)).toBialgHom.toCoalgHom c = c := by
      apply TauCeti.Comodule.ext
      letI := c
      exact corestrictCoact_id
    simp only [corestrictCompactType,he]

include hi

theorem transported_positive_map :
    (positiveRootSubalgebra D.h D.positiveElement).map i.compactLie.toLieHom =
      positiveRootSubalgebra (W).h (W).positiveElement := by
  rw [← hi]
  have hp : t.Positive D.positiveElement (t.e D.positiveElement) := by
    intro α
    rw [t.root_apply, LieEquiv.symm_apply_apply]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact t.map_positive hp hx
  · intro x hx
    exact ⟨t.F.symm x,t.symm.map_positive hp.symm hx,t.F.apply_symm_apply x⟩

theorem highest_transported (τ : CompactType A) (μ : Module.Dual ℂ H) :
    D.IsHighestWeight τ (D.restrictWeight t μ) ↔ (W).IsHighestWeight τ μ := by
  have h := i.pull_highest W D t.e.toLinearEquiv
    (fun T ↦ by rw [← hi]; exact (t.eq T).symm)
    (D.transported_positive_map t hs i hi) τ μ (D.restrictWeight t μ) (fun _ ↦ rfl)
  rw [corestrictSame] at h
  exact h

theorem lowest_transported {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A V) (τ : CompactType A) (h : D.IsLowest c τ) :
    (W).IsLowest c τ := by
  obtain ⟨hτ,μ,hμ,hmin⟩ := h
  obtain ⟨ξ₀,rfl⟩ := (D.restrictWeight t).surjective μ
  refine ⟨hτ,ξ₀,(D.highest_transported t hs i hi τ _).mp hμ,?_⟩
  intro σ ν ho hn
  rw [D.cost_transported,D.cost_transported]
  exact hmin σ _ ho ((D.highest_transported t hs i hi σ ν).mpr hn)

end CompactWeightData
end ClassicalFPP
