import ClassicalFPP.SectionFourCentralOrdinaryNestedRadicals
import ClassicalFPP.OrdinaryHalfDensityFromTrace
import ClassicalFPP.CartanCompactInvariantTrace

/-! The normalized half-density of the actual inner ordinary
parabolic inside the prescribed original content Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "L" => centralOriginalCommonAmbientPair s hs μ
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "N" => centralOriginalCommonInnerRelativeData s hs hpos μ hμ hlen hform

/-- Every tangent vector of the full common compact stabilizer lies
in the compact summand of the original real Cartan decomposition. -/
theorem centralOriginalCommonCompact_tangent_mem_k
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    (L).inclusion D ∈ (originalSymplecticCartanPair n).k := by
  let K := originalSymplecticCartanPair n
  change K.inclusion
    (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ) D) ∈ K.k
  change K.inclusion
    (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ) D) ∈
      complexifiedLieSubalgebra (fixedLieSubalgebra K.theta)
  rw [← K.range_eq_fixed]
  exact ⟨_, rfl⟩

/-- The actual inner ordinary radical has zero adjoint trace at every
tangent vector of the full common compact stabilizer. -/
theorem centralOriginalCommonInnerCompactTraceZero
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    LinearMap.trace ℂ (N).radical.V
      ((N).radical.action ((N).parabolicPair.inclusion D)) = 0 := by
  let K := originalSymplecticCartanPair n
  let F := (R).l.incl.toLinearMap.comp (N).radicalEmbedding
  let U := LinearMap.range F
  let e : (N).radical.V ≃ₗ[ℂ] U :=
    LinearEquiv.ofInjective F
      (fun _ _ h ↦ (N).radical_injective (Subtype.val_injective h))
  let z : g := (L).inclusion D
  have hz : complexificationLieEquiv K.theta z = z := by
    apply (cartan_compact_iff_theta_fixed (P := K) z).mp
    exact centralOriginalCommonCompact_tangent_mem_k s hs μ D
  have hreal : ∀ v ∈ U,
      complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) v ∈ U := by
    intro v hv
    exact centralOriginalCommonInnerRadical_conjugation
      s hs hpos μ hμ hlen hform v hv
  let T : Module.End ℂ U :=
    e.conj ((N).radical.action ((N).parabolicPair.inclusion D))
  have hT (v : U) : (T v : g) = ⁅z, (v : g)⁆ := by
    let w := e.symm v
    have he : F w = v.val := by
      exact congrArg Subtype.val (e.apply_symm_apply v)
    have ha := (N).radical_action ((N).parabolicPair.inclusion D) w
    have hi := DFunLike.congr_fun
      (centralOriginalCommonInnerParabolicPair_inclusion
        s hs hpos μ hμ hlen hform) D
    change ((R).l.incl ((N).radicalEmbedding
      ((N).radical.action ((N).parabolicPair.inclusion D) w))) =
      ⁅z, v.val⁆
    calc
      ((R).l.incl ((N).radicalEmbedding
          ((N).radical.action ((N).parabolicPair.inclusion D) w))) =
          (R).l.incl ⁅((N).parabolicPair.inclusion D :
            centralOriginalInnerParabolic s hs hpos μ hμ hlen hform),
            (N).radicalEmbedding w⁆ := by
        exact congrArg (R).l.incl ha
      _ = ⁅(R).l.incl ((N).parabolicPair.inclusion D),
          (R).l.incl ((N).radicalEmbedding w)⁆ :=
        LieHom.map_lie (R).l.incl _ _
      _ = ⁅z, F w⁆ := by
        have hi' : (R).l.incl ((N).parabolicPair.inclusion D) = z := hi
        rw [hi']
        rfl
      _ = ⁅z, v.val⁆ := by rw [he]
  have htrace : LinearMap.trace ℂ U T = 0 :=
    K.compact_trace_zero_on_real_subspace U hreal z hz T hT
  rw [← LinearMap.trace_conj'
    ((N).radical.action ((N).parabolicPair.inclusion D)) e]
  exact htrace

/-- The actual inner real parabolic has its normalized ordinary
half-density, trivial on the full common compact subgroup and with
differential equal to half the trace of its positive radical. -/
def centralOriginalCommonInnerNormalizedData :
    OrdinaryInduction.NormalizedData (R).leviPair
      (centralOriginalCommonCartanPair s hs μ hlen hform) :=
  OrdinaryInduction.normalizedDataOfTraceZero (N)
    (centralOriginalCommonInnerCompactTraceZero s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour

