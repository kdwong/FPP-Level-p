import AlgebraicFPP.CentralModuloCharacter
import AlgebraicFPP.GroupCharacterConjugation
import ClassicalFPP.CartanCompactKillingForm

/-! The Killing form and the central reduction for a character of a Cartan pair. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "A₁" => ℂ ⊗[ℝ] A

theorem cartan_noncompact_stable (D : AlgebraicGroupLieAlgebra ℂ (A₁)) (Y : 𝔤)
    (hY : Y ∈ P.p) : ⁅P.inclusion D,Y⁆ ∈ P.p := by
  apply (P.mem_noncompact_iff_killingForm_compact_zero _).mpr
  intro Z
  have h : P.inclusion D ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨D,rfl⟩
  refine (LieModule.traceForm_apply_lie_apply' ℂ (𝔤) (𝔤) (P.inclusion D) Y Z.val).trans ?_
  exact neg_eq_zero.mpr ((P.mem_noncompact_iff_killingForm_compact_zero Y).mp hY
    ⟨_,P.k.lie_mem h Z.property⟩)

variable [P.pairCoordinates.Presentation]

theorem cartan_character_reduction (η : GroupLike ℂ (A₁))
    (he : InvariantExtension P.inclusion P.p) (hred : IsLinearlyReductive.{0} (A₁)) :
    CentralModuloCharacter P.inclusion (fun D ↦ tangentFunctional (A₁) D (η : A₁)) := by
  have hp : IsCompl P.p P.inclusion.range.toSubmodule := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact P.isCompl_k_p.symm
  refine central_modulo_character (P := P.pairCoordinates)
    (fun D ↦ tangentFunctional (A₁) D (η : A₁)) (tangent_groupLike_conjugate η)
    P.p hp (killingForm ℂ (𝔤)) (IsKilling.killingForm_nondegenerate ℂ (𝔤))
    (LieModule.traceForm_apply_lie_apply' ℂ (𝔤) (𝔤))
    (LieModule.traceForm_comm ℂ (𝔤) (𝔤)) ?_ he hred
  intro Y hY D
  have hi : P.inclusion D ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨D,rfl⟩
  exact (P.mem_noncompact_iff_killingForm_compact_zero Y).mp hY ⟨_,hi⟩

end ClassicalFPP.ABPTV
