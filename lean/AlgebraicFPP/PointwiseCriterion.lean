import ClassicalFPP.SectionSixCartanForms

/-! The Hermitian criterion on one selected Harish-Chandra module. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

local notation "θ" => complexificationLieEquiv P.theta
local notation "V" X:max => ABPTV.inCoordinates (P := P.pairCoordinates) ρP X

/-- The equivalence of Cartan invariance and Hermiticity for the
specified module, with no condition on other irreducible modules. -/
def HermitianCriterionAt (hP : P.AdjointDefinedOverReal)
    (J : Representations.{0} P.pairCoordinates) : Prop :=
  TwistInvariant J (θ) ↔
    ∃ H : J.InvariantHermitianForm (P.pairCoordinatesConjugation hP), H.toForm.Nondegenerate

/-- It suffices to test the Cartan intertwining relation on the
real Lie algebra. -/
theorem twistInvariant_iff_cartan (X : HC.{0} ρP.pair) :
    TwistInvariant (V X) (θ) ↔ ABPTV.IsIsomorphicToCartanTwist (P := P) ρP X := by
  constructor
  · rintro ⟨T, hk, ht⟩
    refine ⟨T, hk, fun Y v ↦ ?_⟩
    have h := ht ((1 : ℂ) ⊗ₜ[ℝ] P.theta Y) v
    rw [complexificationLieEquiv_tmul, P.isCartan.1 Y] at h
    exact h
  · rintro ⟨T, hk, ht⟩
    refine ⟨T, hk, fun z v ↦ ?_⟩
    change T (X.obj.lieAction ((θ) z) v) = X.obj.lieAction z (T v)
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    | add x y hx hy =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy, map_add, LinearMap.add_apply]
    | tmul c Y =>
      have hc : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, map_smul, complexificationLieEquiv_tmul, map_smul, LinearMap.smul_apply, map_smul,
        ht, P.isCartan.1, map_smul, LinearMap.smul_apply]

/-- Restriction of a nondegenerate form to real points and extension
back to the pair preserve the Hermitian criterion on the same module. -/
theorem hermitianCriterionAt_iff (hP : P.AdjointDefinedOverReal)
    (hsep : SeparatingPointFamily fun k : A →ₐ[ℝ] ℝ ↦ complexPoint A k)
    (X : HC.{0} ρP.pair) :
    HermitianCriterionAt (P := P) hP (V X) ↔
      (ABPTV.IsIsomorphicToCartanTwist (P := P) ρP X ↔ ABPTV.IsHermitian (P := P) ρP X) := by
  unfold HermitianCriterionAt
  refine iff_congr (twistInvariant_iff_cartan (P := P) X) ?_
  constructor
  · rintro ⟨H, hn⟩
    exact ⟨ABPTV.InvariantHermitianForm.ofPairForm X hP H, hn⟩
  · rintro ⟨H, hn⟩
    exact ⟨H.toPairForm X hP hsep, hn⟩

/-- Specialization of the paper's Theorem 2.4 to one constituent. -/
theorem hermitianCriterionAt_of_statement (hP : P.AdjointDefinedOverReal)
    (hsep : SeparatingPointFamily fun k : A →ₐ[ℝ] ℝ ↦ complexPoint A k)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (X : HC.{0} ρP.pair) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (hi : Simple X) (hχ : C.HasRealInfinitesimalCharacter (V X).action) :
    HermitianCriterionAt (P := P) hP (V X) :=
  (hermitianCriterionAt_iff (P := P) hP hsep X).mpr (h24 X C hi hχ)

end ClassicalFPP.SectionSeven
