import ClassicalFPP.SectionFourTrivialEndAssociatedTrace

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private def HasNormalizedEndEvaluation
    {A B g l I : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l] [Fintype I] [DecidableEq I]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (i : I) (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations L)
    (j : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ g)
    (ρ : LieAlgebra.Symplectic.sp {u : I // u ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ Z.V)
    (t : ℂ) : Prop :=
  let V := (N.parameterFunctor χ hP).obj Z
  let ev := N.parameterEvaluation hP χ Z
  ∀ (Y : endLineStabilizer i) (v : V.V),
    ev (V.action (j ⟨Y.val, Y.property.1⟩) v) = endNormalizedInducingAction i ρ t Y (ev v)

variable {n m R j b : ℕ} {I U : Type} [Fintype I] [LinearOrder I] [Fintype U] [DecidableEq U]
    (e : I ⊕ U ≃ Fin n) (ε : Fin n → Bool) (i : I)
    (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (c : Lemma47SplitBlock R j b → ℝ) (hc : ∀ k, 0 < c k) (hi : Function.Injective c)

local notation "Ax" => Fin n ⊕ Fin n
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "x" => lemma47SplitAxis I₀ f c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "A" => symplecticComplexification (I := Fin n)
local notation "σ" => exchangeSignedAxes ε
local notation "ι" => fun a : I ⊕ I ↦ endBlockAxes e (Sum.inl a)
local notation "sp" a => LieAlgebra.Symplectic.sp a ℂ
local notation "p" a => lemma47OriginalSplitParabolicLie n a
local notation "l" a => lemma47OriginalSplitLeviLie n a
local notation "L" a => lemma47SplitLeviPair a
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "restrictCoordinate" a:arg => lemma47SplitCompactComplexRestriction a
local notation "F" => (endCayleyLieEquiv (I := I))
local notation "J" => nativeEndWallLie e ε
local notation "C₀" => {z : I // z ≠ i}

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable (q : Fin m ≃ {z : I // z ≠ i}) (z₀ : Fin b) (rev : Bool)
    (hax : ∀ a : Fin m, e (.inl (q a).val) = f (.inl a))
    (hline : e (.inl i) = f (.inr ⟨.inr (.inr z₀), 0⟩))
    (hs : ∀ a : Fin m, ε (e (.inl (q a).val)) = false)
    (hrev : ε (e (.inl i)) = rev)

local notation "P₀" => (Sum.inl i : I ⊕ I)
local notation "Q₀" => (Sum.inr i : I ⊕ I)
local notation "d₀" => c (Sum.inr (Sum.inr z₀))
local notation "s₀" => if rev then -d₀ else d₀

variable {a y : Fin n → ℝ}
    (hp : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) a v ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) v)
    (t : Lemma47SplitBlock R j b → ℂ)

local notation "t₀" => if rev then -t (Sum.inr (Sum.inr z₀)) else t (Sum.inr (Sum.inr z₀))

variable (φ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hφ : φ.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction a)
    (hBa : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hya : ∀ b d : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y b <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y d →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a b <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) a d)
    (hz : ∀ b : I ⊕ I, OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
      (exchangeSignedAxes ε (endBlockAxes e (Sum.inl b))) = 0)
    (d : ℝ) (hd : 0 < d)
    (hgrade : ∀ b : I ⊕ I, OrdinaryInduction.splitDiagonalWeights (R := ℝ) a
      (exchangeSignedAxes ε (endBlockAxes e (Sum.inl b))) =
        if b = Sum.inl i then d else if b = Sum.inr i then -d else 0)

local notation "N" => lemma47SplitWallNormalizedData a y φ hφ hBa hya
local notation "D" => ((p a).comap (l y).incl)
local notation "χ" => (lemma47AssociatedDeterminantParameters f a t).pullbackAlong
  (lemma47SplitWallParabolicInclusion a y) (lemma47SplitWallParabolicInclusion_tangent a y φ hφ hBa)
  (lemma47SplitWallParabolicInclusion_adjoint a y φ hφ hBa)
local notation "hL" => lemma47SplitWallLevi_preservesBracket y
local notation "j₀" => endWallLeviLie e ε y hz
local notation "jR" => endWall_residualFactorLie i f c q
variable (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (Z : Representations (lemma47SplitLeviPair a))

local notation "Z₀" => lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
local notation "Std" => ((N).parameterFunctor χ hL).obj Z
local notation "ev" => (N).parameterEvaluation hL χ Z

variable
    (E : (lemma47SplitInducingCoefficient f c hc hi aNorm k hk H).V ≃ₗ[ℂ] Z.V)
    (hE : ∀ X v,
      E ((lemma47SplitInducingCoefficient f c hc hi aNorm k hk H).action
        (samePartitionLeviHom (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) a hp X) v) =
          Z.action X (E v))

private abbrev associatedEndWallResidualAction :
    LieAlgebra.Symplectic.sp {z : I // z ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ Z.V :=
  (E.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp ((Z₀).action.comp jR)

local notation "ρ" => associatedEndWallResidualAction i f c hc hi q aNorm k hk H Z E

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
include hax hline hs hrev hE hd hgrade in
/-- The original normalized end differential on the full associated
inducing coefficient. The same residual action occurs at both signs of
the line parameter. -/
theorem endWall_associated_parameterEvaluation
    (hwall : ∀ b d : Ax, (w a (σ d) < w a (σ b) ∧ w y (σ b) = w y (σ d)) ↔
      ∃ u v : I ⊕ I, b = ι u ∧ d = ι v ∧ nativeEndRootSupport i u v) :
    HasNormalizedEndEvaluation («P» := L y) («L» := L a) i (N) hL χ Z j₀ ρ t₀ := by
  intro Y v
  have hY := endWallLie_mem_parabolic e ε i a d hd hgrade Y
  let X : D := ⟨j₀ ⟨Y.val, Y.property.1⟩, hY⟩
  let X₀ := (N).parabolicData.projection X
  have hcoeff : (Z₀).action (samePartitionLeviHom x a hp X₀) =
      (Z₀).action (jR (endResidualLieHom i Y)) :=
    endWall_associated_coefficientAction e ε i f c hc hi q z₀ rev hax hline hs hrev
      hp aNorm k hk H Y hY
  have hZ (v : Z.V) : Z.action ((N).parabolicData.projection X) v = ρ (endResidualLieHom i Y) v := by
    obtain ⟨u, rfl⟩ := E.surjective v
    change Z.action X₀ (E u) = E ((Z₀).action (jR (endResidualLieHom i Y)) (E.symm (E u)))
    rw [LinearEquiv.symm_apply_apply]
    exact (hE X₀ u).symm.trans (congrArg E (LinearMap.congr_fun hcoeff u))
  have hν : (χ).differential X = t₀ * endLineCharacter i Y :=
    endWall_associatedDeterminantDifferential e ε i f c hc hi q z₀ rev hax hline hs hrev hp t Y hY
  have hδ : (N).halfDensity.differential X = (Fintype.card I : ℂ) * endLineCharacter i Y :=
    endWall_halfDensity e ε i a y hwall φ hφ hBa hya Y X rfl
  calc
    _ = Z.action X₀ (ev v) +
      ((N).halfDensity.differential X + (χ).differential X) • ev v :=
      (N).parameterEvaluation_action hL χ Z X v
    _ = _ := by
      change Z.action ((N).parabolicData.projection X) (ev v) +
        ((N).halfDensity.differential X + (χ).differential X) • ev v =
        endNormalizedInducingAction i ρ t₀ Y (ev v)
      have hscalar :
          (N).halfDensity.differential X + (χ).differential X =
            (t₀ + (Fintype.card I : ℂ)) * endLineCharacter i Y := by
        rw [hδ, hν, add_mul, add_comm]
      exact (congrArg₂ (fun u v : Z.V ↦ u + v) (hZ (ev v))
        (congrArg (fun c : ℂ ↦ c • ev v) hscalar)).trans
          (endNormalizedInducingAction_apply i ρ t₀ Y (ev v)).symm

end ClassicalFPP.SectionFour
