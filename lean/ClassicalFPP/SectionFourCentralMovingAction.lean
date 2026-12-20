import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.SectionFourMovingSignEvaluation

/-! Comparison of the evaluated actions in the prescribed ordinary family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

section Central

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "P" => originalSymplecticCartanPair r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "K" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r

variable (J : SRV.InductionGeometry (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
      (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
    (Z : PairModule.{0} J.leviPair)
    (ν : Module.Dual ℂ (centralOriginalCartanGeometry s hs hpos η hη hlen hform).splitSpace)
    (E : Finset (centralOrdinaryLineIndices (n := r) s)) (v : ℂ)

local notation "z" => centralMovingLineDirection hs hpos η hη hlen hform E
local notation "N" => J.data.outer
local notation "χ" => J.data.outerSplit.character ν
local notation "χv" => J.data.outerSplit.character (ν + v • z)
local notation "S" => ((N).parameterFunctor (χ) (P).preservesBracket).obj Z
local notation "Sv" => ((N).parameterFunctor (χv) (P).preservesBracket).obj Z
local notation "ev" => (N).parameterEvaluation (P).preservesBracket (χ) Z
local notation "evv" => (N).parameterEvaluation (P).preservesBracket (χv) Z

/-- The difference of the evaluated actions at two parameters on the
same compact type is the actual moving split functional times the common
inducing-fibre evaluation. The comparison is made on the two ordinary
inductions with the same Levi coefficient. -/
theorem centralMovingLine_compactEvaluation_sub
    {U : Type} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ (K) U]
    (f : letI := (S).coaction; Hom ℂ (K) U (S).V)
    (fv : letI := (Sv).coaction; Hom ℂ (K) U (Sv).V)
    (he : ∀ u : U, (ev) (f u) = (evv) (fv u)) (X : g) (u : U) :
    (evv) ((Sv).action X (fv u)) - (ev) ((S).action X (f u)) =
      (v * z (J.splitProjection X)) • (ev) (f u) := by
  let ζ : Module.Dual ℂ g := v • (z).comp J.splitProjection
  have hspan := centralOrdinaryParabolic_tangent_sum hs hpos η hη hlen hform J
  rw [← show (P).inclusion.range = (P).k from (P).range_eq_fixed] at hspan
  have hp (Y : (N).parabolicData.parabolic) :
      (χv).differential Y - (χ).differential Y = ζ Y.val := by
    rw [J.data.outerSplit.differential, J.data.outerSplit.differential, J.outer_split]
    change ν (J.splitProjection Y.val) + v * z (J.splitProjection Y.val) -
      ν (J.splitProjection Y.val) = v * z (J.splitProjection Y.val)
    exact add_sub_cancel_left _ _
  have hk (D : AlgebraicGroupLieAlgebra ℂ (K)) : ζ ((P).inclusion D) = 0 := by
    let Y : (P).k := ⟨(P).inclusion D, by
      rw [← show (P).inclusion.range = (P).k from (P).range_eq_fixed]
      exact (P).inclusion.mem_range_self D⟩
    change v * z (J.splitProjection Y.val) = 0
    rw [centralMovingLineDirection_compact_zero hs hpos η hη hlen hform J E Y, mul_zero]
  exact (N).parameterEvaluation_action_sub_of_matched_compact_maps (P).preservesBracket Z
    f fv he ζ hp hk hspan X u

end Central

end ClassicalFPP.SectionFour
