import SharedGK.Modules.Basic
import AlgebraicFPP.SpecialUnitaryWeights
import AlgebraicFPP.SpecialUnitaryRealAdjoint
import AlgebraicFPP.SpecialUnitaryTheorem
import AlgebraicFPP.SpecialUnitaryCartanPair
import AlgebraicFPP.SpecialUnitaryCompactImage
import AlgebraicFPP.TheoremCartanChoice

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1020000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV.ScalarCircle

open Langlands.LinearAlgebraicGroups SectionSix SectionNine MatrixRealization

open CompactFactor
set_option quotPrecheck false
variable {G g : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {p q : ℕ} [NeZero (p+q)]
local notation "A₀" => realCoordinate (specialCompact p q)
local notation "s₀" => CompactFactor.restriction (specialCompact p q)
local notation "J" => unitarySignatureMatrix p q

/-- The special unitary case of Theorem 1.1. The Lie coordinates and
the unitary group assertion suffice. The compact pair, its defining
representation and the normalized compact weights are constructed here. -/
theorem theorem11_special_unitary_of_lie_coordinates (H : ClassicalLinearRealGroup G)
    (e : AlgebraicGroupLieAlgebra ℝ G ≃ₗ⁅ℝ⁆ g)
    (θ : g ≃ₗ⁅ℝ⁆ g) (hc : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin (p+q)))
    (ht : ∀ x, M.φ (complexificationLieEquiv θ x) = (J) * M.φ x * (J))
    (hr : ∀ x, M.φ (complexificationConjugation g x) =
      -((J) * (M.φ x).conjTranspose * (J)))
    (hw : letI := specialCompact_finite p q
       ∀ (K : CompactRealization (A₀)) (P : CartanPair (A₀) g),
       P.theta = θ → P.AdjointDefinedOverReal →
       ∀ (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g)),
       D.HasKillingNorm →
       UnitaryDegreeAssertion K (p := p) (q := q) M
         (restrictedColumns p q (ambientPresentation P K.linearlyReductive) (s₀)) D C) :
    Theorem11 G H := by
  apply InvariantDifferentials.theorem11_of_cartan_choices H e
  intro C
  letI := specialCompact_finite p q
  obtain ⟨K⟩ := specialCompact_realization p q
  have hf (x) : M.φ x ∈ UnitarySection.compact (UnitarySection.row p q) ↔
      complexificationLieEquiv θ x = x := by
    rw [signature_fixed,← ht,M.injective.eq_iff]
  obtain ⟨P,hP,he⟩ := specialCompact_cartan p q K θ hc M hf
  letI R := ambientPresentation P K.linearlyReductive
  let ρ := restrictedColumns p q R (s₀)
  have hk := (specialCompact_equation p q).2
  have hρ := restrictedColumns_action p q R (s₀) hk M.φ he
  have hi := specialCompact_image p q R
  have hu := specialCompact_unitary p q R
  have ha := real_adjoint_of_columns (P := P) K (p := p) (q := q) M ρ hr hρ hi hu
  obtain ⟨D,hD⟩ := specialCompact_weights (p := p) (q := q) P M
    (by rw [hP]; exact ht) hr K.algebraicPoints hk
  exact theorem11_special_unitary (P := P) K (p := p) (q := q) M ρ D C H e
    ha hk hD hr hρ (restrictedColumns_closed p q R (s₀) (CompactFactor.surjective _))
    hi hu (hw K P hP ha D C hD)

end ABPTV.ScalarCircle
end ClassicalFPP
