import ClassicalFPP.RightInductionCrossCompactAction
import ClassicalFPP.LieRestrictionTensorEvaluation
import ClassicalFPP.CompactCoinvariantTensorCoherence

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.GKModule

universe u

section FiniteRestriction

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates A g} {Q : PairCoordinates B g}
  (r : PairCoordinates.CompactRestriction P Q) (T : GKModule.{u} P) [FiniteDimensional ℂ T.V]

theorem finiteDimensional_restrictCompact : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

theorem finiteDimensional_restrictCompactFunctor_obj :
    FiniteDimensional ℂ ((restrictCompactFunctor r).obj T).V :=
  finiteDimensional_restrictCompact r T

end FiniteRestriction

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

section Compact

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates A g} {Q : PairCoordinates B g}
  (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)

local notation:max "G" T:arg => tensorRight (finiteDualModule hB T) hB

/-- Evaluation of the dual of a coefficient map is precomposition. -/
theorem tensorDualEval_factorMap {T T' : GKModule.{u} Q}
    [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ T) (V : GKModule.{u} Q) (z : ((G T).obj V).V) (t : T'.V) :
    tensorDualEval hB T' V
        (linearMap (tensorRightFactorMap hB V (finiteDualModuleMap hB b)) z) t =
      tensorDualEval hB T V z (linearMap b t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul v φ =>
    change tensorDualEval hB T' V
        (v ⊗ₜ[ℂ] linearMap (finiteDualModuleMap hB b) φ) t = _
    rw [tensorDualEval_tmul, tensorDualEval_tmul]
    rfl

variable (r : PairCoordinates.CompactRestriction P Q)
  (T U : GKModule.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]

local notation "T₀" => restrictCompact r T
local notation "U₀" => restrictCompact r U
local notation "TU₀" => restrictCompact r (tensorProduct T U hA)

local instance : FiniteDimensional ℂ (TU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance : FiniteDimensional ℂ (tensorProduct (T₀) (U₀) hB).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance : FiniteDimensional ℂ (((tensorRight U hA) ⋙ restrictCompactFunctor r).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance : FiniteDimensional ℂ ((restrictCompactFunctor r ⋙ tensorRight (U₀) hB).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

/-- Compact restriction does not change the successive evaluations of a
tensor with two finite contragredients. -/
theorem restrictCompactTensorDualCompIso_eval
    (V : GKModule.{u} Q) (z : (((G (U₀)) ⋙ (G (T₀))).obj V).V)
    (t : T.V) (u : U.V) :
    tensorDualEval hB (TU₀) V
        (linearMap ((restrictCompactTensorDualCompIso r hA hB T U).hom.app V) z)
        (t ⊗ₜ[ℂ] u) =
      tensorDualEval hB (U₀) V (tensorDualEval hB (T₀) ((G (U₀)).obj V) z t) u := by
  let a := (tensorDualCompIso hB (T₀) (U₀)).hom.app V
  let e : (TU₀) ≅ tensorProduct (T₀) (U₀) hB := (restrictCompactTensorIso r hA hB U).app T
  change tensorDualEval hB (TU₀) V
      (linearMap (tensorRightFactorMap hB V (finiteDualModuleMap hB e.hom)) (linearMap a z))
      (t ⊗ₜ[ℂ] u) = _
  exact (tensorDualEval_factorMap hB e.hom V (linearMap a z) (t ⊗ₜ[ℂ] u)).trans
    (tensorDualCompIso_eval hB (T₀) (U₀) V z t u)

end Compact

end ClassicalFPP.GKModule

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "r" => Q.compactLiePairRestriction hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "U" => (ResK).obj
  (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
local notation:max "T₀" T:arg => restrictCompact (r) T
local notation:max "G" T:arg => tensorRight (finiteDualModule hB (T₀ T)) hB

local instance : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ 𝔤)
local instance (T : GKModule.{u} (K)) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (tensorProduct T (U) hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (U).V))

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transposed adjoint coefficient for the compact pair evaluates by
the original ambient Lie algebra action. -/
theorem cohomologicalCompactAdjointCoefficient_eval
    (X : GKModule.{u} Q.ambientPair) (v : X.V) (x : 𝔤) :
    tensorDualEval hB (T₀ (U)) ((ResM).obj X)
        (linearMap (Q.cohomologicalCompactAdjointCoefficient hC hB X) v) x =
      X.action x v := by
  let A := adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential
  let A₀ := restrictCompact Q.compactPairRestriction A
  letI : FiniteDimensional ℂ A.V := inferInstanceAs (FiniteDimensional ℂ 𝔤)
  letI : FiniteDimensional ℂ A₀.V := inferInstanceAs (FiniteDimensional ℂ 𝔤)
  let ν := restrictedAdjointAction Q.compactPairRestriction
    P.preservesBracket P.adjoint_differential hB
  let f := (transposeTensorEvaluation hB A₀ ν).app X
  let k := zuckermanLieRestrictionCoefficientIso P.k Q.compactPairRestriction (r) rfl hB
    (P.compactLiePair_adjoint hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (P.compactLiePair_inclusion hC) (Q.compactLieAtLeviGroup_inclusion hC) A
  have hk (w : (tensorProduct X (finiteDualModule hB A₀) hB).V) :
      linearMap (k.hom.app X) w = w := by
    let k₀ : (tensorProduct X (finiteDualModule hB A₀) hB).V →ₗ[ℂ]
        (tensorProduct X (finiteDualModule hB A₀) hB).V := linearMap (P := (M)) (k.hom.app X)
    have he : k₀ = LinearMap.id := by
      apply TensorProduct.ext'
      intro z φ
      rfl
    exact LinearMap.congr_fun he w
  change tensorDualEval hB (T₀ (U)) ((ResM).obj X)
    (linearMap (k.hom.app X) (linearMap f v)) x = _
  rw [hk]
  exact (transposeTensorEvaluation_apply hB A₀ ν X v x).trans
    (restrictedAdjointAction_apply Q.compactPairRestriction P.preservesBracket
      P.adjoint_differential hB X v x)

variable {T T' : GKModule.{u} (P.compactLiePair hC)}
  [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]

local notation "TU" => tensorProduct T (U) hC
local notation:max "Φ" X:arg => (G T).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
  (restrictCompactTensorDualCompIso (r) hC hB T (U)).hom.app ((ResM).obj X)
local notation:max "Ψ" X:arg b:arg => tensorRightFactorMap hB ((ResM).obj X)
  (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map b))

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the cochain coefficients, the action between two compact types is
the linear extension of the ambient Lie action evaluated on pure tensors. -/
theorem cohomologicalCompactCrossCoefficient_eval
    (X : GKModule.{u} Q.ambientPair) (b : T' ⟶ (TU))
    (z : ((G T).obj ((ResM).obj X)).V) (v' : T'.V) :
    tensorDualEval hB (T₀ T') ((ResM).obj X)
        (linearMap (Φ X ≫ Ψ X b) z) v' =
      TensorProduct.lift
        (LinearMap.flip X.action.toLinearMap ∘ₗ
          (tensorDualEval hB (T₀ T) ((ResM).obj X) z))
        (linearMap b v') := by
  let V := (ResM).obj X
  let a := Q.cohomologicalCompactAdjointCoefficient hC hB X
  let k := restrictCompactTensorDualCompIso (r) hC hB T (U)
  let b₀ : T₀ T' ⟶ T₀ (TU) := (restrictCompactFunctor (r)).map b
  let w := linearMap (k.hom.app V) (linearMap ((G T).map a) z)
  let F := tensorDualEval hB (T₀ (TU)) V w
  let F' := TensorProduct.lift
    (LinearMap.flip X.action.toLinearMap ∘ₗ (tensorDualEval hB (T₀ T) V z))
  have hF : F = F' := by
    apply TensorProduct.ext'
    intro v x
    change tensorDualEval hB (T₀ (TU)) V
        (linearMap (k.hom.app V) (linearMap ((G T).map a) z)) (v ⊗ₜ[ℂ] x) =
      X.action x (tensorDualEval hB (T₀ T) V z v)
    exact (restrictCompactTensorDualCompIso_eval hC hB (r) T (U) V (linearMap ((G T).map a) z) v x).trans
      ((congrArg (fun y ↦ tensorDualEval hB (T₀ (U)) V y x)
         (tensorDualEval_map hB (T₀ T) a z v)).trans
        (Q.cohomologicalCompactAdjointCoefficient_eval hC hB X _ x))
  exact (tensorDualEval_factorMap hB b₀ V w v').trans (LinearMap.congr_fun hF (linearMap b v'))

end ClassicalFPP.ProperThetaStableParabolic
