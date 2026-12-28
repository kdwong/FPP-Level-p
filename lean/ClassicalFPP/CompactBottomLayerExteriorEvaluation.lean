import ClassicalFPP.CompactBottomLayerIncomingPairing

noncomputable section

set_option maxHeartbeats 700000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "N" => Q.compactOppositeNilradical
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "Tr" => restrictCompact (Q.compactLiePairRestriction hC) T
local instance exteriorEvaluationRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "TD" => finiteDualModule hB (Tr)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "JX" => relativePairProjectiveResolutionArbitrary
  (H) (MP) (Q.compactLeviTangentPair hC hB) (hM)
  (Q.compactLeviTangentPair_adjoint hC hB) hB
  (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
  (Q.compactLeviTangentPair_full hC hB) (UM) (ℓ) (hℓ) (hℓ₁)
local notation "Zdeg" => relativeExteriorGKModule (H) (MP) (Q.compactLeviTangentPair hC hB)
  (hM) (Q.compactLeviTangentPair_adjoint hC hB) hB
  (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC) Q.degree
local notation "gZ" => Q.compactBottomLayerGeneratorComoduleHom hC hB Z
local notation "Gen" => Q.compactBottomLayerIncomingCoefficient S hS hC hB j₀ hj₀ Z
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "HD" => restrictedHermitianDualFunctor (γ) hB (hM)
local notation "MX" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JX))
  ℂ (Functor.obj (HD) (op (Tr)))
local notation "CE" => Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ

private def incomingExteriorMap (v : Z.V) :
    (⋀[ℂ]^Q.degree (N)) →ₗ[ℂ] ((JX).complex.X Q.degree).V where
  toFun w := Gen w v
  map_add' w w' := by
    simp only [compactBottomLayerIncomingCoefficient, relativeResolutionGenerator,
      map_add, TensorProduct.add_tmul]
  map_smul' a w := by
    simp only [compactBottomLayerIncomingCoefficient, relativeResolutionGenerator,
      map_smul, RingHom.id_apply]
    with_unfolding_all rfl

/-- On a decomposable exterior vector, the actual standard coefficient has
precisely the prescribed nilradical generator arguments. -/
theorem compactBottomLayerIncomingCoefficient_ιMulti (y : Fin Q.degree → N) (v : Z.V) :
    Gen (exteriorPower.ιMulti ℂ Q.degree y) v =
      compactLieInducedGenerator (H) (Zdeg).action
        (exteriorPower.ιMulti ℂ Q.degree
          (fun i ↦ (H).toSubmodule.mkQ ((y i).val.val : P.k))) ⊗ₜ[ℂ] (gZ) v := by
  simp only [compactBottomLayerIncomingCoefficient, relativeResolutionGenerator,
      exteriorPower.map_apply_ιMulti]
  rfl

private def conjugateCoefficientEvaluation (v : Z.V) (t : T.V)
    (q : Chains (N) (CY).V Q.degree) : (⋀[ℂ]^Q.degree (N)) →ₗ[ℂ] ℂ where
  toFun w := conj (CE (w ⊗ₜ[ℂ] v) t q)
  map_add' w w' := by
    simp only [compactBottomLayerCoefficientEvaluation, TensorProduct.add_tmul,
      map_add, TensorProduct.map_add_left, LinearMap.comp_apply, LinearMap.add_apply]
  map_smul' a w := by
    simp only [compactBottomLayerCoefficientEvaluation, ← TensorProduct.smul_tmul',
      map_smulₛₗ, TensorProduct.map_smul_left, LinearMap.comp_apply, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul, map_mul, starRingEnd_self_apply]

/-- The normalized original cocycle identity on decomposable generators
determines its value on EVERY exterior coefficient. The coefficient chain
and its original averaging, if present, are retained unchanged. -/
theorem compactBottomLayerExtCocycle_exterior_evaluation
    (ψ : (MX).cycles Q.degree) (q : Chains (N) (CY).V Q.degree)
    (hgen : ∀ (y : Fin Q.degree → N) (v : Z.V) (t : T.V),
      restrictedHermitianEvaluation (Tr) (γ) hB (hM)
          (linearMap ((MX).iCycles Q.degree ψ)
            (compactLieInducedGenerator (H) (Zdeg).action
              (exteriorPower.ιMulti ℂ Q.degree
                (fun i ↦ (H).toSubmodule.mkQ ((y i).val.val : P.k))) ⊗ₜ[ℂ] (gZ) v)) t =
        conj (CE (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t q)) :
    ∀ (w : ⋀[ℂ]^Q.degree (N)) (v : Z.V) (t : T.V),
      restrictedHermitianEvaluation (Tr) (γ) hB (hM)
          (linearMap ((MX).iCycles Q.degree ψ) (Gen w v)) t =
        conj (CE (w ⊗ₜ[ℂ] v) t q) := by
  intro w v t
  let f := (((restrictedHermitianEvaluation (Tr) (γ) hB (hM)).flip t).comp
    (linearMap ((MX).iCycles Q.degree ψ))).comp
      (incomingExteriorMap Q S hS hC hB j₀ hj₀ Z v)
  have he : f = conjugateCoefficientEvaluation Q hC hB Z T hreal φ bZ v t q := by
    apply exteriorPower.linearMap_ext
    ext y
    change restrictedHermitianEvaluation (Tr) (γ) hB (hM)
      (linearMap ((MX).iCycles Q.degree ψ) (Gen (exteriorPower.ιMulti ℂ Q.degree y) v)) t = _
    rw [compactBottomLayerIncomingCoefficient_ιMulti]
    exact hgen y v t
  exact LinearMap.congr_fun he w

end ClassicalFPP.ProperThetaStableParabolic
