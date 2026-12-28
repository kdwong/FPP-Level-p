import ClassicalFPP.AlgebraicHermitianScalarUniqueness
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.RealPointHermitianAlgebraic
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCAlgebraicHermitianScalarUniqueness

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

universe u

variable {A₀ g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (X : Langlands.HarishChandra.HC.{u} ρX.pair)

/-- Infinitesimal invariance over the real Lie algebra extends by complex
linearity to the conjugate complex Lie algebra. -/
theorem InvariantHermitianForm.complexLieInvariant (H : ABPTV.InvariantHermitianForm (P := P) ρX X)
    (x : ℂ ⊗[ℝ] g₀) (v w : X.obj.V) :
    H.toForm (X.obj.lieAction x v) w =
      H.toForm v (-X.obj.lieAction (realLieConjugation g₀ x) w) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, map_add, map_neg, neg_add, hx, hy]
  | tmul z Y =>
      have hr := H.property.2.2 Y v w
      have hb : H.toForm (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) w =
          H.toForm v (-X.obj.lieAction (1 ⊗ₜ[ℝ] Y) w) := by
        simpa only [map_neg] using eq_neg_of_add_eq_zero_left hr
      have ht (a : ℂ) : a ⊗ₜ[ℝ] Y = a • (1 ⊗ₜ[ℝ] Y) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      calc
        H.toForm (X.obj.lieAction (z ⊗ₜ[ℝ] Y) v) w =
            (starRingEnd ℂ) z * H.toForm (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) w := by
              rw [ht, map_smul, LinearMap.smul_apply, map_smulₛₗ,
                LinearMap.smul_apply, smul_eq_mul]
        _ = (starRingEnd ℂ) z * H.toForm v (-X.obj.lieAction (1 ⊗ₜ[ℝ] Y) w) := by rw [hb]
        _ = H.toForm v (-X.obj.lieAction (realLieConjugation g₀ (z ⊗ₜ[ℝ] Y)) w) := by
          change _ = H.toForm v (-X.obj.lieAction ((starRingEnd ℂ) z ⊗ₜ[ℝ] Y) w)
          rw [ht ((starRingEnd ℂ) z), map_smul, LinearMap.smul_apply]
          simp only [map_neg, map_smul, smul_eq_mul, mul_neg, neg_mul, one_mul]

/-- A real-point invariant Hermitian form is an invariant form for the
complexified algebraic pair whenever real points separate regular functions. -/
def InvariantHermitianForm.toPairForm
    (hP : P.AdjointDefinedOverReal)
    (hsep : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))
    (H : ABPTV.InvariantHermitianForm (P := P) ρX X) :
    (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).InvariantHermitianForm (P.pairCoordinatesConjugation hP) where
  toForm := H.toForm
  hermitian := H.property.1
  lieInvariant := H.complexLieInvariant X
  compactInvariant := by
    have hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
      fun a b hab => hsep a b (fun k => hab (complexPoint A₀ k))
    intro p v w
    change H.toForm
      (atPoint ((CoordinateConjugation.complexification A₀).point p).ofConv
        (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction v) (atPoint p.ofConv (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction w) = H.toForm v w
    apply hermitian_at_complexPoints_of_realPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction H.toForm hsep _ hB
    intro k v w
    exact H.property.2.1 k v w

/-- Restriction to the real points and real Lie algebra of the Cartan pair
preserves an invariant Hermitian form. -/
def InvariantHermitianForm.ofPairForm
    (hP : P.AdjointDefinedOverReal)
    (H : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).InvariantHermitianForm (P.pairCoordinatesConjugation hP)) :
    ABPTV.InvariantHermitianForm (P := P) ρX X := by
  refine ⟨H.toForm, H.hermitian, ?_, ?_⟩
  · intro k v w
    have h := H.compactInvariant (toConv (complexPoint A₀ k)) v w
    change H.toForm
      (atPoint ((CoordinateConjugation.complexification A₀).point
        (toConv (complexPoint A₀ k))).ofConv (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction v)
      (ABPTV.actAtRealPoint (P := P) ρX X k w) = H.toForm v w at h
    rwa [complexificationConjugation_fixed_realPoint] at h
  · intro Y v w
    have h := H.lieInvariant ((1 : ℂ) ⊗ₜ[ℝ] Y) v w
    change H.toForm (X.obj.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) v) w =
      H.toForm v (-X.obj.lieAction (realLieConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y)) w) at h
    have hc : realLieConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y := by
      change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y) = _
      simp only [complexificationConjugation_tmul, map_one]
    apply eq_neg_iff_add_eq_zero.mp
    simpa only [hc, map_neg] using h

/-- On an irreducible admissible Harish–Chandra module, every nonzero
invariant Hermitian form differs from a nondegenerate one by one real scalar. -/
theorem InvariantHermitianForm.scalar_of_finiteMultiplicity
    (hP : P.AdjointDefinedOverReal)
    (hsep : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))
    {ι : Type u} [DecidableEq ι]
    (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (H G : ABPTV.InvariantHermitianForm (P := P) ρX X)
    (hH : H.Nondegenerate) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  have hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
    fun a b hab => hsep a b (fun k => hab (complexPoint A₀ k))
  exact ABPTV.pair_forms_scalar_of_finiteMultiplicity X
    (P.pairCoordinatesConjugation hP) hB P.preservesBracket
    D hD hDfin i₀ h₀ hX
    (H.toPairForm X hP hsep) (G.toPairForm X hP hsep) hH hG

end ClassicalFPP.ABPTV
