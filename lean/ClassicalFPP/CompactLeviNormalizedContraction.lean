import ClassicalFPP.CompactLeviVolumeNormalization
import ClassicalFPP.DeterminantChainContraction

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.LieCochain

private theorem determinantChainContraction_cast_apply
    {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {m j k : ℕ} (hm : m = j + k) (x : ⋀[ℂ]^j W)
    (ω : Module.Dual ℂ (⋀[ℂ]^m W)) (u : U) (v : Fin k → W) :
    determinantChainContraction m j k (x ⊗ₜ[ℂ] (ω ⊗ₜ[ℂ] u)) v =
      ω ((LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[ℂ]^n W) hm)).symm
        (wedgeProduct x (exteriorPower.ιMulti ℂ k v))) • u := by
  subst m
  exact determinantChainContraction_apply j k x ω u v

end ClassicalFPP.LieCochain

namespace ClassicalFPP.ProperThetaStableParabolic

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

variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)

/-- In the actual compact relative quotient, the normalized determinant contraction
on a conjugate nilradical chain is the scalar Hermitian determinant pairing. -/
theorem compactLeviNormalizedContraction_apply
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (x : ⋀[ℂ]^Q.degree (N)) (y : Fin Q.degree → N) (u : U) :
    LieCochain.determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (exteriorPower.map Q.degree (jC)
          (conjugateExteriorEquiv Q.compactOppositeToPositiveConjugation Q.degree x) ⊗ₜ[ℂ]
            (((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1) ⊗ₜ[ℂ] u))
        ((jN) ∘ y) =
      (conj (φ x) * φ (exteriorPower.ιMulti ℂ Q.degree y)) • u := by
  let a := exteriorPower.map Q.degree (jC)
    (conjugateExteriorEquiv Q.compactOppositeToPositiveConjugation Q.degree x)
  have he : (Q.compactLeviDeterminantDegreeEquiv hC).symm
      (wedgeProduct a (exteriorPower.ιMulti ℂ Q.degree ((jN) ∘ y))) =
        Q.compactLeviPairedTopExterior hC x (exteriorPower.ιMulti ℂ Q.degree y) :=
    congrArg (fun t : ⋀[ℂ]^Q.degree (W) ↦
      (Q.compactLeviDeterminantDegreeEquiv hC).symm (wedgeProduct a t))
        (exteriorPower.map_apply_ιMulti (jN) y).symm
  have h := LieCochain.determinantChainContraction_cast_apply
    (Q.finrank_compactLeviQuotient_sum hC) a
    ((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1) u ((jN) ∘ y)
  exact h.trans (congrArg (fun z : ℂ ↦ z • u)
    ((congrArg ((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1) he).trans
      (Q.compactLeviNormalizedDualDeterminant_pair hC hB φ x
        (exteriorPower.ιMulti ℂ Q.degree y))))

/-- The same actual relative contraction recovers the full inducing coefficient
pairing on elementary tensors, without a positivity assumption. -/
theorem compactLeviNormalizedContraction_coefficient (hP : P.AdjointDefinedOverReal)
    (Z : Representations.{u} Q.leviPair) (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP))
    (x : ⋀[ℂ]^Q.degree (N)) (y : Fin Q.degree → N) (v w : Z.V) :
    LieCochain.determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (exteriorPower.map Q.degree (jC)
          (conjugateExteriorEquiv Q.compactOppositeToPositiveConjugation Q.degree x) ⊗ₜ[ℂ]
            (((Q.compactLeviNormalizedDualDeterminant hC hB φ).symm 1) ⊗ₜ[ℂ] b.toForm v w))
        ((jN) ∘ y) =
      Q.compactBottomLayerCoefficientSourceForm hC hB hP Z φ b
        (x ⊗ₜ[ℂ] v) (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] w) := by
  apply (Q.compactLeviNormalizedContraction_apply hC hB φ x y (b.toForm v w)).trans
  change (conj (φ x) * φ (exteriorPower.ιMulti ℂ Q.degree y)) * b.toForm v w =
    lineTensorHermitianForm φ b.toForm
      (x ⊗ₜ[ℂ] v) (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] w)
  exact (lineTensorHermitianForm_tmul φ b.toForm x
    (exteriorPower.ιMulti ℂ Q.degree y) v w).symm

end ClassicalFPP.ProperThetaStableParabolic
