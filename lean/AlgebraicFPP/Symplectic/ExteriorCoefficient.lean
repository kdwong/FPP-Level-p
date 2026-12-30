import AlgebraicFPP.Symplectic.ExteriorRelative
import ClassicalFPP.ParabolicRationalNormalization

/-! The two actions on the exterior product of inducing modules. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open SectionTen
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I g h C D₀ n l : Type}
  [CommRing C] [HopfAlgebra ℂ C] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing n] [LieAlgebra ℂ n] [LieRing l] [LieAlgebra ℂ l]
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℂ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] 
  {X : GKCoordinates C n} [X.Presentation] {L : GKCoordinates D₀ l} [L.Presentation]
  {N : RelativeNormalizedInductionData X L}
  {S : GKCoordinates (ℂ ⊗[ℝ] B) h} [D : S.Presentation]
  {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S
local notation "T" => productPairCoordinates Q.ambientPair S
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S Q.compactPairRestriction
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S)
local notation "Tl" => productPairCoordinates Q.leviPair S
local notation "j" => productParabolicEquiv Q.q (p₂)

private theorem tensor_correction {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (F₁ F₂ : Module.End ℂ (U ⊗[ℂ] V)) (c : ℂ)
    (he : ∀ u v, F₁ (u ⊗ₜ[ℂ] v) = F₂ (u ⊗ₜ[ℂ] v) + c • (u ⊗ₜ[ℂ] v)) (w : U ⊗[ℂ] V) :
    F₁ w = F₂ w + c • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add,hu,hv,map_add,smul_add,add_add_add_comm]
  | tmul u v => exact he u v

private theorem tensor_point_correction {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (c c' : RationalRepresentation I U)
    (e : RationalRepresentation B V) (p : (J) →ₐ[ℂ] ℂ) (a : ℂ)
    (hc : ∀ u, atPoint (p.comp (productCoordinateInl I B).toAlgHom) c u =
      a • atPoint (p.comp (productCoordinateInl I B).toAlgHom) c' u)
    (v : U ⊗[ℂ] V) :
    atPoint p (productRationalTensor c e) v = a • atPoint p (productRationalTensor c' e) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add,hv,hw,map_add,smul_add]
  | tmul v w =>
    rw [productRationalTensor_atPoint,productRationalTensor_atPoint,hc,TensorProduct.smul_tmul']

namespace ExteriorRelative
variable (d : ExteriorRelative N Q S)
variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S)

local notation "Z₀" => productPairTensor Q.leviPair S hJ Z Y
local notation "Z₁" => productPairTensor Q.parabolicPair (wholePair S) hJ
  (Q.normalizedParabolic Z) (wholeModule S Y)
local notation "W₀" => productParabolicCoefficient Q.q (p₂) Q.parabolicPair
  (wholePair S) hJ (Q.normalizedParabolic Z) (wholeModule S Y)

theorem coefficient_action (x : Q.q) (y : (⊤ : LieSubalgebra ℂ h))
    (v : Z.V ⊗[ℂ] Y.V) :
    (W₀).action ((j) (x,y)) v =
      (show Z.V ⊗[ℂ] Y.V from (Z₀).action (Q.projection x,y.val) v) +
        LinearMap.trace ℂ Q.u (Q.radicalAction x) • v := by
  change (Z₁).action ((j).symm ((j) (x,y))) v = _
  rw [(j).symm_apply_apply]
  refine tensor_correction (U := Z.V) (V := Y.V) ((Z₁).action (x,y))
    ((Z₀).action (Q.projection x,y.val)) _ ?_ v
  intro v w
  change Q.leviDeterminantTwist Z.action (Q.projection x) v ⊗ₜ[ℂ] w +
    v ⊗ₜ[ℂ] Y.action y.val w =
      Z.action (Q.projection x) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action y.val w +
        LinearMap.trace ℂ Q.u (Q.radicalAction x) • (v ⊗ₜ[ℂ] w)
  rw [Q.leviDeterminantTwist_apply,Q.trace_radicalAction_eq_trace_levi x,
    TensorProduct.add_tmul,← TensorProduct.smul_tmul',add_right_comm]

theorem coefficient_point (p : (J) →ₐ[ℂ] ℂ) (v : Z.V ⊗[ℂ] Y.V) :
    atPoint p (W₀).coaction v =
      (p.comp (productCoordinateInl I B).toAlgHom) Q.determinantCharacter •
        atPoint p (Z₀).coaction v := by
  rw [productParabolicCoefficient_coaction,productPairTensor_coaction,
    productPairTensor_coaction,wholeModule_coaction]
  refine tensor_point_correction (I := I) (B := B) (U := Z.V) (V := Y.V)
    (Q.normalizedParabolic Z).coaction Z.coaction Y.coaction p _ ?_ v
  intro w
  unfold ProperThetaStableParabolic.normalizedParabolic
    ProperThetaStableParabolic.inflateParabolic
  rw [Representations.inflate_coaction]
  exact Q.normalizedLevi_atPoint_action Z _ w

end ExteriorRelative
end ClassicalFPP.SectionFour
