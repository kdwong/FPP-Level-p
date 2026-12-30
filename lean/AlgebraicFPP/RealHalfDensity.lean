import AlgebraicFPP.Symplectic.EvaluationTrace
import AlgebraicFPP.Symplectic.TraceConjugation
import AlgebraicFPP.CartanTwistGroups
import Mathlib.Tactic.LinearCombination

/-! Real and compact directions in the normalization of a scalar inducing line. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

theorem trace_ad_of_abelian {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (h : ∀ x y : l, ⁅x, y⁆ = 0) (x : l) :
    LinearMap.trace ℂ l (LieAlgebra.ad ℂ l x) = 0 := by
  have hz : LieAlgebra.ad ℂ l x = 0 := LinearMap.ext (fun y ↦ h x y)
  rw [hz, map_zero]

/-- For a scalar action, the equality of the full weights at adjoint
directions gives a real split differential and a purely imaginary
residual coefficient. -/
theorem split_scalar_identities (x y u d : ℂ)
    (h : -y + d + u = conj x + d + conj u) :
    (u + 1 / 2 * (x - y)).im = 0 ∧
    conj (x - 1 / 2 * (x - y)) + (x - 1 / 2 * (x - y)) = 0 := by
  have he : y = u - conj x - conj u := by linear_combination -h
  rw [he]
  constructor
  · apply Complex.conj_eq_iff_im.mp
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, map_sub, Complex.conj_conj]
    ring
  · simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, map_sub, Complex.conj_conj]
    ring

namespace OrdinaryInduction.NormalizedData

open CompactMultiplicity
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation] (N : NormalizedData P.pairCoordinates M)

local notation "q" => N.parabolicData.parabolic

/-- The modular half-density has real differential at each real
parabolic direction. -/
theorem halfDensity_real (hP : P.AdjointDefinedOverReal)
    (hs : Function.Surjective N.parabolicData.projection)
    (hl : ∀ U, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l U) = 0)
    (hq : ∀ X ∈ q, complexificationConjugation g X ∈ q)
    (U : q) (hu : complexificationConjugation g U.val = U.val) :
    conj (N.halfDensity.differential U) = N.halfDensity.differential U := by
  have he := trace_parabolic_conjugate (P.pairCoordinatesConjugation hP) (q) hq U U hu
  rw [N.halfDensity_eq_parabolicTrace hs hl, map_mul, map_div₀, map_one, map_ofNat, ← he]

/-- The differential is unchanged on adding a compact tangent
direction, since the half-density has trivial compact character. -/
theorem halfDensity_eq_of_compact_difference
    (hi : ∀ X : q, X.val ∈ P.k → X ∈ N.parabolicData.parabolicPair.inclusion.range)
    (U V : q) (hu : (U - V).val ∈ P.k) :
    N.halfDensity.differential U = N.halfDensity.differential V := by
  obtain ⟨D, hD⟩ := hi _ hu
  apply sub_eq_zero.mp
  rw [← map_sub, ← hD]
  change N.halfDensity.differential (N.parabolicData.parabolicPair.inclusion D) = 0
  rw [N.halfDensity.tangent, N.compact_trivial]
  change Coalgebra.counit (R := ℂ) (D.val 1) = 0
  rw [D.val.map_one_eq_zero, map_zero]

end OrdinaryInduction.NormalizedData
end ClassicalFPP
