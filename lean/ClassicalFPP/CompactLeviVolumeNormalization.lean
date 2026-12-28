import ClassicalFPP.CompactLeviQuotientSplit
import ClassicalFPP.ConjugateDeterminantVolume
import ClassicalFPP.CompactBottomLayerHermitianCoefficient

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "C" => P.k.comap Q.u.incl
local notation "N" => Q.compactOppositeNilradical
local notation "H" => Q.compactLeviTangent hC
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)

local instance volumePositiveFinite : FiniteDimensional ℂ (C) :=
  Module.Finite.of_injective Q.compactPositiveRadicalSpaceEquiv.toLinearMap
    Q.compactPositiveRadicalSpaceEquiv.injective

local instance volumeOppositeFinite : FiniteDimensional ℂ (N) :=
  Module.Finite.of_injective Q.compactOppositeNilradicalSpaceEquiv.toLinearMap
    Q.compactOppositeNilradicalSpaceEquiv.injective

/-- The actual compact relative dimension is the sum of the two nilradical dimensions. -/
theorem finrank_compactLeviQuotient_sum : Module.finrank ℂ (W) = Q.degree + Q.degree := by
  simpa only [two_mul] using Q.finrank_compactLeviTangentQuotient hC

include hC hB in
private theorem finrank_positive_compact_radical : Module.finrank ℂ (C) = Q.degree := by
  have he := (Q.compactLeviQuotientSplit hC).finrank_eq
  rw [Module.finrank_prod, Q.finrank_compactOppositeNilradical hC hB,
    Q.finrank_compactLeviQuotient_sum hC] at he
  omega

private def positiveVolumeBasis : Module.Basis (Fin Q.degree) ℂ (C) :=
  (Module.finBasis ℂ (C)).reindex (finCongr (Q.finrank_positive_compact_radical hC hB))

private def oppositeVolumeBasis : Module.Basis (Fin Q.degree) ℂ (N) :=
  (Module.finBasis ℂ (N)).reindex (finCongr (Q.finrank_compactOppositeNilradical hC hB))

/-- The degree identification used between the actual relative determinant and the split determinant. -/
def compactLeviDeterminantDegreeEquiv :
    (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] (⋀[ℂ]^(Q.degree + Q.degree) (W)) :=
  LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[ℂ]^n (W)) (Q.finrank_compactLeviQuotient_sum hC))

/-- The actual exterior product of a conjugate compact nilradical vector and
an opposite nilradical vector, in the true top degree of the relative quotient. -/
def compactLeviPairedTopExterior (x y : ⋀[ℂ]^Q.degree (N)) :
    ⋀[ℂ]^(Module.finrank ℂ (W)) (W) :=
  (Q.compactLeviDeterminantDegreeEquiv hC).symm
    (exteriorSumMap (Q.compactLeviQuotientSplit hC) Q.degree Q.degree
      (conjugateExteriorEquiv Q.compactOppositeToPositiveConjugation Q.degree x ⊗ₜ[ℂ] y))

variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)

/-- A volume coordinate on the actual compact relative determinant, normalized
by the chosen coordinate on the actual compact opposite determinant. -/
def compactLeviNormalizedVolumeCoordinate : (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ :=
  (Q.compactLeviDeterminantDegreeEquiv hC).trans
    (pairedDeterminantCoordinate (Q.compactLeviQuotientSplit hC)
      (Q.positiveVolumeBasis hC hB) (Q.oppositeVolumeBasis hC hB)
      Q.compactOppositeToPositiveConjugation φ)

/-- The scalar identification of the dual relative determinant used in compact middle duality. -/
def compactLeviNormalizedDualDeterminant :
    Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ :=
  dualLineCoordinate (Q.compactLeviNormalizedVolumeCoordinate hC hB φ)

/-- Contraction by the normalized actual relative volume gives precisely the
positive scalar line pairing on the actual opposite determinant, including degree zero. -/
theorem compactLeviNormalizedVolumeCoordinate_pair (x y : ⋀[ℂ]^Q.degree (N)) :
    Q.compactLeviNormalizedVolumeCoordinate hC hB φ (Q.compactLeviPairedTopExterior hC x y) =
      conj (φ x) * φ y := by
  change pairedDeterminantCoordinate (Q.compactLeviQuotientSplit hC)
    (Q.positiveVolumeBasis hC hB) (Q.oppositeVolumeBasis hC hB)
    Q.compactOppositeToPositiveConjugation φ
      ((Q.compactLeviDeterminantDegreeEquiv hC)
        ((Q.compactLeviDeterminantDegreeEquiv hC).symm
          (exteriorSumMap (Q.compactLeviQuotientSplit hC) Q.degree Q.degree
            (conjugateExteriorEquiv Q.compactOppositeToPositiveConjugation Q.degree x ⊗ₜ[ℂ] y)))) = _
  exact (congrArg (pairedDeterminantCoordinate (Q.compactLeviQuotientSplit hC)
    (Q.positiveVolumeBasis hC hB) (Q.oppositeVolumeBasis hC hB)
    Q.compactOppositeToPositiveConjugation φ)
      ((Q.compactLeviDeterminantDegreeEquiv hC).apply_symm_apply _)).trans
    (pairedDeterminantCoordinate_pair _ _ _ _ _ x y)

/-- The inverse image of one under the actual middle-duality determinant
normalization is the volume giving the specified Hermitian determinant pairing. -/
theorem compactLeviNormalizedDualDeterminant_pair (x y : ⋀[ℂ]^Q.degree (N)) :
    ((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1)
      (Q.compactLeviPairedTopExterior hC x y) = conj (φ x) * φ y := by
  exact (LinearMap.congr_fun
    (dualLineCoordinate_symm_one (Q.compactLeviNormalizedVolumeCoordinate hC hB φ))
    (Q.compactLeviPairedTopExterior hC x y)).trans
      (Q.compactLeviNormalizedVolumeCoordinate_pair hC hB φ x y)

/-- The chosen actual relative volume gives a positive Hermitian orientation on the opposite determinant. -/
theorem compactLeviNormalizedDualDeterminant_positive (x : ⋀[ℂ]^Q.degree (N)) (hx : x ≠ 0) :
    0 < (((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1)
      (Q.compactLeviPairedTopExterior hC x x)).re := by
  rw [Q.compactLeviNormalizedDualDeterminant_pair hC hB φ, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]
  exact Complex.normSq_pos.mpr (fun h ↦ hx (φ.injective (h.trans (map_zero φ).symm)))

/-- This very same middle-duality normalization recovers the previously defined
actual Hermitian coefficient form on elementary determinant tensors. -/
theorem compactLeviNormalizedDualDeterminant_coefficient (hP : P.AdjointDefinedOverReal)
    (Z : Representations.{u} Q.leviPair) (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP))
    (x y : ⋀[ℂ]^Q.degree (N)) (v w : Z.V) :
    ((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1)
        (Q.compactLeviPairedTopExterior hC x y) * b.toForm v w =
      Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b (x ⊗ₜ[ℂ] v) (y ⊗ₜ[ℂ] w) := by
  change ((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1)
      (Q.compactLeviPairedTopExterior hC x y) * b.toForm v w =
    lineTensorHermitianForm φ b.toForm (x ⊗ₜ[ℂ] v) (y ⊗ₜ[ℂ] w)
  exact (congrArg (fun a : ℂ ↦ a * b.toForm v w)
    (Q.compactLeviNormalizedDualDeterminant_pair hC hB φ x y)).trans
      (lineTensorHermitianForm_tmul φ b.toForm x y v w).symm

end ClassicalFPP.ProperThetaStableParabolic
