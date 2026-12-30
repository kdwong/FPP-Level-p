import ClassicalFPP.OrdinaryHalfDensityFromTrace
import ClassicalFPP.CartanCompactInvariantTrace

/-! The Section 4 half-density argument for any real-defined relative radical. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

/-- A relative radical defined over the original real form has the ordinary
half-density, by the compact trace theorem used in Section 4. -/
def ordinaryNormalizedDataOfRealRadical (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : SectionFour.RelativeNormalizedInductionData P.pairCoordinates M)
    (hreal : ∀ v ∈ LinearMap.range N.radicalEmbedding,
      complexificationConjugation g₀ v ∈ LinearMap.range N.radicalEmbedding) :
    OrdinaryInduction.NormalizedData P.pairCoordinates M := by
  apply OrdinaryInduction.normalizedDataOfTraceZero N
  intro D
  let g := ℂ ⊗[ℝ] g₀
  let T := LinearMap.range N.radicalEmbedding
  let E := LinearEquiv.ofInjective N.radicalEmbedding N.radical_injective
  let x : g := N.ambientPair.inclusion D
  have hxk : x ∈ P.k := by
    have he : P.inclusion.range = P.k := P.range_eq_fixed
    have hr : x ∈ P.inclusion.range :=
      ⟨N.compact.tangent D, (DFunLike.congr_fun N.compact.inclusion_eq D).symm⟩
    exact (congrArg (fun a : LieSubalgebra ℂ g ↦ x ∈ a) he).mp hr
  have hx := P.complexificationTheta_fixed hxk
  let A := N.radical.action (N.parabolicPair.inclusion D)
  let A' := E.conj A
  have hA (t : T) : (A' t : g) = ⁅x, t.val⁆ := by
    have ht : N.radicalEmbedding (E.symm t) = t.val :=
      congrArg Subtype.val (E.apply_symm_apply t)
    have hi : ((N.parabolicPair.inclusion D : N.parabolic) : g) = x :=
      DFunLike.congr_fun N.parabolic_inclusion D
    change N.radicalEmbedding (A (E.symm t)) = ⁅x, t.val⁆
    calc
      N.radicalEmbedding (A (E.symm t)) =
          ⁅((N.parabolicPair.inclusion D : N.parabolic) : g), N.radicalEmbedding (E.symm t)⁆ :=
        N.radical_action (N.parabolicPair.inclusion D) (E.symm t)
      _ = ⁅x, t.val⁆ := by rw [hi, ht]
  have htrace := P.compact_trace_zero_on_real_subspace T hreal x hx A' hA
  rw [LinearMap.trace_conj' A E] at htrace
  exact htrace

end ClassicalFPP.CartanPair
