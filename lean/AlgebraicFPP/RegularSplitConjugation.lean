import AlgebraicFPP.RegularSplitData
import ClassicalFPP.CartanEigenspaces

/-! The Cartan involution and real conjugation on a split Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]


local notation "M" => splitLevi P H

local notation "σ" => complexificationConjugation g

/-- The Cartan involution preserves the zero eigenspace of ad H. -/
def splitLeviTheta (hp : (θ) H = -H) : (Z) →ₗ[ℂ] (Z) :=
  ((θ).toLinearMap.comp (Z).incl.toLinearMap).codRestrict (Z).toSubmodule (by
    intro X
    change ⁅H, (θ) X.val⁆ = 0
    have h := congrArg (θ) (show ⁅H, X.val⁆ = 0 from X.property)
    rw [LieEquiv.map_lie, hp, neg_lie, map_zero, neg_eq_zero] at h
    exact h)

theorem splitLeviTheta_fixes (hp : (θ) H = -H)
    (D : AlgebraicGroupLieAlgebra ℂ (B)) :
    splitLeviTheta P H hp ((M).inclusion D) = (M).inclusion D := by
  apply Subtype.ext
  change (θ) (P.inclusion (coordinateTangentMap (u) D)) =
    P.inclusion (coordinateTangentMap (u) D)
  apply (cartan_compact_iff_complexTheta_fixed P _).mp
  rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
  exact ⟨_, rfl⟩

/-- The involution induces minus the identity modulo the compact
tangent algebra. This statement includes a disconnected stabilizer. -/
theorem splitLeviTheta_quotient (hp : (θ) H = -H) (X : Z) :
    (LinearMap.range (M).inclusion.toLinearMap).mkQ (splitLeviTheta P H hp X) =
      -(LinearMap.range (M).inclusion.toLinearMap).mkQ X := by
  let Y := splitLeviTheta P H hp X + X
  have hk : Y.val ∈ P.k := by
    apply (cartan_compact_iff_complexTheta_fixed P _).mpr
    change (θ) ((θ) X.val + X.val) = (θ) X.val + X.val
    rw [map_add, parabolic_complexTheta_involutive (P := P), add_comm]
  obtain ⟨D, hd⟩ := stabilizer_tangent P H ⟨Y.val, hk⟩ Y.property
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨D, Subtype.ext hd⟩

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H) (hp : complexificationLieEquiv P.theta H = -H)
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]

local notation "N" => splitInduction P H K hP hr hp
local notation "π₀" => (N).parabolicData.projection

/-- The Levi projection preserves real directions. The conjugate
of its value is another centralizing element with the same image
modulo the positive radical. -/
theorem split_projection_real (X : (N).parabolicData.parabolic)
    (hx : (σ) X.val = X.val) : (σ) ((π₀) X).val = ((π₀) X).val := by
  let Y := (π₀) X
  have hy : (σ) Y.val ∈ (Z) := by
    change ⁅H, (σ) Y.val⁆ = 0
    have h := congrArg (σ) (show ⁅H, Y.val⁆ = 0 from Y.property)
    rw [LieHom.map_lie, hr, map_zero] at h
    exact h
  let W : Z := ⟨_, hy⟩
  let U : (N).parabolicData.parabolic :=
    ⟨W.val, adjointCentralizer_le_nonnegative H W.property⟩
  have hU : (π₀) U = W := projection_fixed P H K hP hr hp W
  have hd : X.val - Y.val ∈ (adjointGradingRadical H).toSubmodule := by
    rw [adjointGradingRadical_eq_positiveAdjointSpace H
      (eigenspaces_span P H hr hp) (eigenvalues_real P H hr hp)]
    exact projection_difference P H K hP hr hp X
  have hw : X.val - W.val ∈ positiveAdjointSpace H := by
    have he := real_radical H (eigenspaces_span P H hr hp) (eigenvalues_real P H hr hp)
      hr (X.val - Y.val) hd
    rw [map_sub, hx] at he
    rw [← adjointGradingRadical_eq_positiveAdjointSpace H
      (eigenspaces_span P H hr hp) (eigenvalues_real P H hr hp)]
    exact he
  rw [← positive_radical P H K hP hr hp, (N).parabolicData.radical_range] at hw
  obtain ⟨V, hv, hv'⟩ := hw
  have he : V = X - U := Subtype.ext hv'
  change (π₀) V = 0 at hv
  rw [he, map_sub, hU] at hv
  exact congrArg Subtype.val (sub_eq_zero.mp hv).symm

end ClassicalFPP.OrdinaryGrading
