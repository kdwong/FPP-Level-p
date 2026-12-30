import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleCompactConjugation
import AlgebraicFPP.ScalarCircleDeterminantPairExistence
import AlgebraicFPP.UnitaryScalarProjection
import AlgebraicFPP.ScalarCircleFirstLevelRestriction

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV.ScalarCircle
variable {A₀ g₀ J l L : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [Group J] [LieRing l] [LieAlgebra ℝ l] [Group L]
  {Q : HarishChandraPair J (ℂ ⊗[ℝ] l)} (j : L →* J)
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

  {n : ℕ} [NeZero n] {ρ : Representation ℂ (Points (ℂ ⊗[ℝ] A₀)) (Fin n → ℂ)}
  {τ : Representation ℂ J (Fin n → ℂ)}
open SectionSix SectionNine MatrixRealization

variable (M : MatrixRealization (ℂ ⊗[ℝ] g₀) (Fin n))
  (U : (ℂ ⊗[ℝ] l) ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
  (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))

/-- All the hypotheses in the restriction argument concern the
defining matrices, except for the first-level assertion on the
larger unitary pair. No descent of an inducing module is assumed. -/
theorem firstLevel_of_unitary_columns
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) = 1)
    (hM : ∀ x, M.φ (complexificationConjugation g₀ x) =
      unitarySignatureConjugation B (M.φ x))
    (hU : ∀ x : l, U (1 ⊗ₜ[ℝ] x) ∈ unitarySignatureLie B)
    (hρ : IsGKModule (ambient P ha) ρ (columns M.φ))
    (hτ : IsGKModule Q τ (columns U.toLieHom))
    (hr : ClosedColumns (ambient P ha).group ρ) (ht : ClosedColumns Q.group τ)
    (hh : ∀ X, (∃ k, ρ k = X) ↔ (∃ j, τ j = X) ∧ LinearMap.det X = 1)
    (hs : ∀ t : ℂˣ, ∃ y, τ y = (t : ℂ) • 1)
    (σ : J →* J) (hj : ∀ c, σ (j c) = j c)
    (hc : CompactConjugation τ σ)
    (hk : CompactConjugation ρ (fun k ↦ (ambientPresentation P ha).pointsEquiv.symm
       ((CoordinateConjugation.complexification A₀).point
         ((ambientPresentation P ha).pointsEquiv k))))
    (h : ∀ E : DeterminantPair (ambient P ha) Q (Fintype.card (Fin n)),
      (∀ k t, τ (E.q (k,t)) = (t : ℂ) • ρ k) →
      (∀ X, E.p X = M.traceProjection (U X)) →
      (∀ X, E.d X = traceCharacter (U X)) →
      FirstLevelInDegrees j ha E D C) : FirstLevelAssertion ha D C := by
  obtain ⟨E,hq,hp,hd,he⟩ := exists_pair_of_columns M U hρ hτ hr ht hh hs
  refine firstLevel_down j ha E D C ?_ σ hj
    (compact_subgroup_conjugation E.q hq (ClosedColumns.faithful Q.group τ ht) hc hk)
    (compact_scalar_conjugation E.q hq (ClosedColumns.faithful Q.group τ ht) hc) ?_ ?_ (h E hq hp hd)
  · intro c
    rw [he]
    exact unitary_determinant hc _ (hj c)
  · intro x
    rw [hp]
    exact traceProjection_real B hB M hM ⟨_,hU x⟩
  · intro x
    rw [hd]
    exact traceCharacter_skew B hB ⟨_,hU x⟩

end ABPTV.ScalarCircle
end ClassicalFPP
