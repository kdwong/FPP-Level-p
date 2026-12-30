import SharedGK.Modules.Basic
import AlgebraicFPP.SpecialUnitaryTraceless
import AlgebraicFPP.ConnectedCartanInclusion
import AlgebraicFPP.LinearTraceProjection
import AlgebraicFPP.CompactSubgroupRealization

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear
open ABPTV SectionFour SectionSix
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val
local notation "P₀" => compactUnitaryMatrixPair p q
local notation "V" => (Fin (p+q) → ℂ)
local notation "C₀" => compactUnitaryFactorCoordinates p q
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionNine
local notation "s₀" => restriction (specialCompact p q)
local notation "A₀" => realCoordinate (specialCompact p q)
local notation "B₀" => ℂ ⊗[ℝ] (A₀)

/-- Restricting the defining matrix pair to determinant one produces
a connected compact realization. -/
theorem specialCompact_realization :
    Nonempty (CompactRealization (A₀)) :=
  (UnitaryMatrixCoordinates.compactProduct p q).real_closure (specialCompact p q)

theorem specialCompact_finite : Algebra.FiniteType ℂ (B₀) := by
  letI : Algebra.FiniteType ℂ (B) :=
    compactLeviComplexCoordinate_finiteType (p + q) (compactFactorSignedLevel p q 1)
  exact Algebra.FiniteType.of_surjective (s₀).toAlgHom (surjective _)

variable [NeZero (p + q)] {g : Type} [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- The connected compact real form has Lie algebra
𝔰(𝔲(p) ⊕ 𝔲(q)). Its defining representation has the prescribed
differential in the special unitary Lie algebra. -/
theorem specialCompact_cartan (K : CompactRealization (A₀))
    (θ : g ≃ₗ⁅ℝ⁆ g) (ht : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin (p+q)))
    (hθ : ∀ x, M.φ x ∈ UnitarySection.compact (UnitarySection.row p q) ↔
      complexificationLieEquiv θ x = x) :
    ∃ Q : CartanPair (A₀) g, Q.theta = θ ∧
      ∀ D, M.φ (Q.inclusion D) = (P₀).inclusion (coordinateTangentMap (s₀) D) := by
  letI : Algebra.FiniteType ℂ (B) :=
    compactLeviComplexCoordinate_finiteType (p + q) (compactFactorSignedLevel p q 1)
  let T := compactPullback (P₀) (s₀)
  letI : T.Presentation := compactPullbackPresentation (P₀) (s₀)
    (compactUnitaryMatrixPresentation p q) (surjective _) K.algebraicPoints K.linearlyReductive
  have he (x : UnitaryMatrixLie p q) :
      x ∈ T.inclusion.range ↔ x ∈ UnitarySection.compact (UnitarySection.row p q) ∧
        x.trace = 0 := specialCompact_tangent p q x
  refine cartan_subpair T K.algebraicPoints (specialCompact_equation p q).2 θ ht M.φ
    M.injective ?_ ?_
  · intro D
    exact M.contains_trace_kernel _ ((he _).mp ⟨D,rfl⟩).2
  intro x
  simp only [he, hθ, M.trace_phi, eq_self_iff_true, and_true]

end ClassicalFPP.CompactFactor
