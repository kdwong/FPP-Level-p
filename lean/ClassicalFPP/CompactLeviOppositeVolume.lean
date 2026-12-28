import ClassicalFPP.CompactLeviVolumeNormalization
import ClassicalFPP.ExteriorProductSign
import ClassicalFPP.DeterminantChainContraction

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

private theorem signedCoordinate_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V ≃ₗ[ℂ] ℂ) (a : ℂ) (ha : a * a = 1)
    (x y : V) (z : ℂ) (hxy : x = a • y) (hy : f y = z) : a * f x = z := by
  rw [hxy, f.map_smul, hy, smul_eq_mul, ← mul_assoc, ha, one_mul]

namespace ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "C" => P.k.comap Q.u.incl
local notation "N" => Q.compactOppositeNilradical
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)
local notation "jC" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inl ℂ (C) (N))
local notation "jN" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inr ℂ (C) (N))

private abbrev oppositeVolumeSign : ℂ := (-1 : ℂ) ^ (Q.degree * Q.degree)

private theorem oppositeVolumeSign_sq : Q.oppositeVolumeSign * Q.oppositeVolumeSign = 1 := by
  change (-1 : ℂ) ^ (Q.degree * Q.degree) * (-1 : ℂ) ^ (Q.degree * Q.degree) = 1
  rw [← mul_pow]
  simp

/-- The top exterior product in the order used by opposite nilradical chains. -/
def compactLeviOppositeTopExterior (x y : ⋀[ℂ]^Q.degree (N)) :
    ⋀[ℂ]^(Module.finrank ℂ (W)) (W) :=
  (Q.compactLeviDeterminantDegreeEquiv hC).symm
    (wedgeProduct (exteriorPower.map Q.degree (jN) x)
      (exteriorPower.map Q.degree (jC)
        (conjugateExteriorEquiv Q.compactOppositeToPositiveConjugation Q.degree y)))

/-- The actual opposite-first exterior product differs from the conjugate-first
product by the Koszul sign in the induction degree. -/
theorem compactLeviOppositeTopExterior_swap (x y : ⋀[ℂ]^Q.degree (N)) :
    Q.compactLeviOppositeTopExterior hC x y =
      (-1 : ℂ) ^ (Q.degree * Q.degree) • Q.compactLeviPairedTopExterior hC y x := by
  have h := wedgeProduct_sameDegree_swap Q.degree
    (exteriorPower.map Q.degree (jN) x)
    (exteriorPower.map Q.degree (jC)
      (conjugateExteriorEquiv Q.compactOppositeToPositiveConjugation Q.degree y))
  exact (congrArg (Q.compactLeviDeterminantDegreeEquiv hC).symm h).trans
    ((Q.compactLeviDeterminantDegreeEquiv hC).symm.map_smul _ _)

variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)

/-- The relative volume coordinate with the sign required for opposite-first chains. -/
def compactLeviOppositeVolumeCoordinate : (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ :=
  (Q.compactLeviNormalizedVolumeCoordinate hC hB φ).trans
    (LinearEquiv.smulOfNeZero ℂ ℂ Q.oppositeVolumeSign
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

/-- In opposite-first order the corrected volume gives the Hermitian scalar
pairing, conjugate-linear in the tested vector. -/
theorem compactLeviOppositeVolumeCoordinate_pair (x y : ⋀[ℂ]^Q.degree (N)) :
    Q.compactLeviOppositeVolumeCoordinate hC hB φ (Q.compactLeviOppositeTopExterior hC x y) =
      conj (φ y) * φ x := by
  change Q.oppositeVolumeSign *
    Q.compactLeviNormalizedVolumeCoordinate hC hB φ (Q.compactLeviOppositeTopExterior hC x y) = _
  exact signedCoordinate_apply (Q.compactLeviNormalizedVolumeCoordinate hC hB φ)
    Q.oppositeVolumeSign Q.oppositeVolumeSign_sq _ _ _
    (Q.compactLeviOppositeTopExterior_swap hC x y)
    (Q.compactLeviNormalizedVolumeCoordinate_pair hC hB φ y x)

/-- The dual determinant coordinate for the opposite-first middle-degree comparison. -/
def compactLeviOppositeDualDeterminant :
    Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ :=
  dualLineCoordinate (Q.compactLeviOppositeVolumeCoordinate hC hB φ)

/-- The inverse image of one under the corrected dual coordinate is exactly
the volume yielding the positive Hermitian determinant pairing. -/
theorem compactLeviOppositeDualDeterminant_pair (x y : ⋀[ℂ]^Q.degree (N)) :
    ((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1)
      (Q.compactLeviOppositeTopExterior hC x y) = conj (φ y) * φ x := by
  exact (LinearMap.congr_fun
    (dualLineCoordinate_symm_one (Q.compactLeviOppositeVolumeCoordinate hC hB φ))
    (Q.compactLeviOppositeTopExterior hC x y)).trans
      (Q.compactLeviOppositeVolumeCoordinate_pair hC hB φ x y)

/-- The corrected determinant coordinate is positive on nonzero opposite-first diagonals. -/
theorem compactLeviOppositeDualDeterminant_positive (x : ⋀[ℂ]^Q.degree (N)) (hx : x ≠ 0) :
    0 < (((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1)
      (Q.compactLeviOppositeTopExterior hC x x)).re := by
  have h := Q.compactLeviOppositeDualDeterminant_pair hC hB φ x x
  have hr := congrArg Complex.re h
  have hz : 0 < (conj (φ x) * φ x).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr (fun he ↦ hx (φ.injective (he.trans (map_zero φ).symm)))
  exact hr.symm ▸ hz

/-- Contraction of an opposite nilradical chain against conjugate positive
arguments has the corrected Hermitian normalization. The determinant coefficient
is transported along the actual equality of the relative dimension with twice the degree. -/
theorem compactLeviOppositeContraction_apply
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (x : ⋀[ℂ]^Q.degree (N)) (y : Fin Q.degree → N) (u : U) :
    LieCochain.determinantChainContraction (Q.degree + Q.degree) Q.degree Q.degree
        (exteriorPower.map Q.degree (jN) x ⊗ₜ[ℂ]
          ((((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1).comp
            (Q.compactLeviDeterminantDegreeEquiv hC).symm.toLinearMap) ⊗ₜ[ℂ] u))
        ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y) =
      (conj (φ (exteriorPower.ιMulti ℂ Q.degree y)) * φ x) • u := by
  let a := exteriorPower.map Q.degree (jN) x
  have hy := (congrArg (exteriorPower.map Q.degree (jC))
    (conjugateExteriorEquiv_ιMulti Q.compactOppositeToPositiveConjugation Q.degree y)).trans
      (exteriorPower.map_apply_ιMulti (jC) (Q.compactOppositeToPositiveConjugation ∘ y))
  have he : (Q.compactLeviDeterminantDegreeEquiv hC).symm
      (wedgeProduct a (exteriorPower.ιMulti ℂ Q.degree
        ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y))) =
      Q.compactLeviOppositeTopExterior hC x (exteriorPower.ιMulti ℂ Q.degree y) :=
    congrArg (fun t : ⋀[ℂ]^Q.degree (W) ↦
      (Q.compactLeviDeterminantDegreeEquiv hC).symm (wedgeProduct a t)) hy.symm
  have h := LieCochain.determinantChainContraction_apply Q.degree Q.degree a
    (((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1).comp
      (Q.compactLeviDeterminantDegreeEquiv hC).symm.toLinearMap) u
    ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y)
  exact h.trans (congrArg (fun z : ℂ ↦ z • u)
    ((congrArg ((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1) he).trans
      (Q.compactLeviOppositeDualDeterminant_pair hC hB φ x
        (exteriorPower.ιMulti ℂ Q.degree y))))

/-- In the opposite-first order, the actual contraction recovers the inducing
coefficient form with the tested determinant vector in the first Hermitian argument. -/
theorem compactLeviOppositeContraction_coefficient (hP : P.AdjointDefinedOverReal)
    (Z : Representations.{u} Q.leviPair) (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP))
    (x : ⋀[ℂ]^Q.degree (N)) (y : Fin Q.degree → N) (v w : Z.V) :
    LieCochain.determinantChainContraction (Q.degree + Q.degree) Q.degree Q.degree
        (exteriorPower.map Q.degree (jN) x ⊗ₜ[ℂ]
          ((((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1).comp
            (Q.compactLeviDeterminantDegreeEquiv hC).symm.toLinearMap) ⊗ₜ[ℂ] b.toForm v w))
        ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y) =
      Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b
        (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) (x ⊗ₜ[ℂ] w) := by
  apply (Q.compactLeviOppositeContraction_apply hC hB φ x y (b.toForm v w)).trans
  change (conj (φ (exteriorPower.ιMulti ℂ Q.degree y)) * φ x) * b.toForm v w =
    lineTensorHermitianForm φ b.toForm
      (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) (x ⊗ₜ[ℂ] w)
  exact (lineTensorHermitianForm_tmul φ b.toForm
    (exteriorPower.ιMulti ℂ Q.degree y) x v w).symm

end ProperThetaStableParabolic
end ClassicalFPP
