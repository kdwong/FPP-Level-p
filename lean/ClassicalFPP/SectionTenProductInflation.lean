import ClassicalFPP.SectionTenFactoredPoint
import ClassicalFPP.SectionTenIdentifiedAction
import ClassicalFPP.SectionTenTensorInflation
import ClassicalFPP.SectionTenProductPairs
import ClassicalFPP.SectionTenProductRadical
import ClassicalFPP.SectionTenCoinducedTransport

/-! The normalized parabolic module of an exterior product. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} [R.pairCoordinates.Presentation] {P : CartanPair A g} [P.pairCoordinates.Presentation] {S : CartanPair B h} [S.pairCoordinates.Presentation]

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


open RationalComodule
open RationalCoinduction
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  {F : RealFactors R P S} {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]
  {Q' : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B))} [Q'.ambientPair.Presentation]

local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "p₂" => (⊤ : LieSubalgebra ℂ (M))
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S.pairCoordinates)
local notation "Tl" => productPairCoordinates Q.leviPair S.pairCoordinates
local notation "Tg" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "ιJ" => BialgEquiv.refl ℂ (J)

namespace ParabolicFactors
variable (a : ParabolicFactors F Q Q') (u : Identifies (A := ℂ ⊗[ℝ] (I ⊗[ℝ] B)) (B := ℂ ⊗[ℝ] (I ⊗[ℝ] B))
    (productPairCoordinates Q.ambientPair S.pairCoordinates) Q'.ambientPair
    (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] (I ⊗[ℝ] B))) F.e)

variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S.pairCoordinates)

local notation "Z₀" => productPairTensor Q.leviPair S.pairCoordinates hJ Z Y
local notation "Z₁" => productPairTensor Q.parabolicPair (wholePair S.pairCoordinates) hJ
  (Q.normalizedParabolic Z) (wholeModule S.pairCoordinates Y)
local notation "W₀" => productParabolicCoefficient Q.q (p₂) Q.parabolicPair
  (wholePair S.pairCoordinates) hJ (Q.normalizedParabolic Z) (wholeModule S.pairCoordinates Y)
local notation "Z₂" => Identifies.pull (a.levi_pair u) hJ (Z₀)
local notation "W₂" => Identifies.pull (a.parabolic_pair u) hJ (W₀)


theorem normalized_action (x : Q'.q) (v : Z.V) (w : Y.V) :
    ((a.parabolic_pair u).pull hJ (W₀)).action x (v ⊗ₜ[ℂ] w) =
      @Add.add (Z.V ⊗[ℂ] Y.V) inferInstance
        (((a.levi_pair u).pull hJ (Z₀)).action (Q'.projection x) (v ⊗ₜ[ℂ] w))
        (LinearMap.trace ℂ Q'.u (Q'.radicalAction x) • (v ⊗ₜ[ℂ] w)) := by
  let e := productParabolicEquiv Q.q (p₂)
  change (Z₁).action (e.symm (e (addTop Q.q (M) (a.parabolicEquiv x)))) (v ⊗ₜ[ℂ] w) =
    @Add.add (Z.V ⊗[ℂ] Y.V) inferInstance
      ((Z₀).action (a.leviEquiv (Q'.projection x)) (v ⊗ₜ[ℂ] w))
      (LinearMap.trace ℂ Q'.u (Q'.radicalAction x) • (v ⊗ₜ[ℂ] w))
  rw [e.symm_apply_apply,a.projection,a.radical_trace,productPairTensor_action_tmul,
    productPairTensor_action_tmul]
  let y := (a.parabolicEquiv x).1
  let z := (a.parabolicEquiv x).2
  change Q.leviDeterminantTwist Z.action (Q.projection y) v ⊗ₜ[ℂ] w +
      v ⊗ₜ[ℂ] Y.action z w =
    Z.action (Q.projection y) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action z w +
      LinearMap.trace ℂ Q.u (Q.radicalAction y) • (v ⊗ₜ[ℂ] w)
  rw [Q.leviDeterminantTwist_apply,Q.trace_radicalAction_eq_trace_levi y,
    TensorProduct.add_tmul,← TensorProduct.smul_tmul',add_right_comm]

theorem normalized_point (p : (J) →ₐ[ℂ] ℂ) (v : Z.V) (w : Y.V) :
    atPoint p (W₂).coaction (v ⊗ₜ[ℂ] w) =
      p Q'.determinantCharacter • atPoint p (Z₂).coaction (v ⊗ₜ[ℂ] w) := by
  let k := p.comp (productCoordinateInl I B).toAlgHom
  let t := p.comp (productCoordinateInr I B).toAlgHom
  exact factored_point (V := Z.V) (W := Y.V) p k t
    (W₂).coaction (W₀).coaction (Z₁).coaction (Z₂).coaction (Z₀).coaction
    v w (Q.normalizedParabolic Z).coaction (Q.normalizedLevi Z).coaction Z.coaction
    (wholeModule S.pairCoordinates Y).coaction Y.coaction
    (p Q'.determinantCharacter) (k Q.determinantCharacter)
    ((a.parabolic_pair u).point_fixed hJ (W₀) p (v ⊗ₜ[ℂ] w))
    (productParabolicCoefficient_coaction Q.q (p₂) Q.parabolicPair
      (wholePair S.pairCoordinates) hJ (Q.normalizedParabolic Z) (wholeModule S.pairCoordinates Y))
    (productPairTensor_atPoint Q.parabolicPair (wholePair S.pairCoordinates) hJ
      (Q.normalizedParabolic Z) (wholeModule S.pairCoordinates Y) p v w)
    ((a.levi_pair u).point_fixed hJ (Z₀) p (v ⊗ₜ[ℂ] w))
    (productPairTensor_atPoint Q.leviPair S.pairCoordinates hJ Z Y p v w)
    (Representations.inflate_coaction Q.projection Q.parabolic_projection_inclusion
      Q.projection_rational (Q.normalizedLevi Z))
    (wholeModule_coaction S.pairCoordinates Y) (a.radical_determinant u p)
    (Q.normalizedLevi_atPoint_action Z k v)

/-- Both the trace and the rational character in the normalization
are those of the original nilradical. -/
theorem normalized_inflation : Q'.IsNormalizedInflation (Z₂) (W₂) := by
  exact tensor_inflation Q' hJ (Z₂) (W₂) (LinearEquiv.refl ℂ (Z.V ⊗[ℂ] Y.V))
    (LinearEquiv.refl ℂ (Z.V ⊗[ℂ] Y.V)) (a.normalized_action u hJ Z Y)
    (a.normalized_point u hJ Z Y)

end ParabolicFactors
end ClassicalFPP.SectionTen
