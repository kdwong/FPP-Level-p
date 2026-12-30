import ClassicalFPP.SectionFourTrivialPlaneAssociatedProjection

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private def HasNormalizedPlaneEvaluation
    {A B g l S : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations L)
    (j : S → g) (d : S → Module.End ℂ Z.V) : Prop :=
  let V := (N.parameterFunctor χ hP).obj Z
  let ev := N.parameterEvaluation hP χ Z
  ∀ (Y : S) (v : V.V), ev (V.action (j Y) v) = d Y (ev v)

variable {n m R j b : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin 3 ⊕ I ≃ Fin n) (ε : Fin n → Bool)
    (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (c : Lemma47SplitBlock R j b → ℝ) (hc : ∀ i, 0 < c i) (hi : Function.Injective c)

local notation "Ax" => Fin n ⊕ Fin n
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "J₀" => Lemma47SplitBlock R j b
local notation "x" => lemma47SplitAxis I₀ f c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "L" a => lemma47SplitLeviPair a
local notation "l" a => lemma47OriginalSplitLeviLie n a
local notation:max "parabolic" a:arg => lemma47OriginalSplitParabolicLie n a
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation "r" a => lemma47SplitCompactComplexRestriction a
local notation "J" => signedExchangeSymplecticLieBlock e ε
local notation "σ" => exchangeSignedAxes ε
local notation "ax" i:arg => e (Sum.inl i)
local notation:max "axisPos" i:arg => σ (Sum.inl (ax i))
local notation "lo" => (fun i j : Fin 3 ↦ i = 2 ∧ j ≠ 2)
local notation "up" => (fun i j : Fin 3 ↦ j = 2 ∧ i ≠ 2)
local notation:max "Root" S:arg i:arg j:arg => (∃ p q : Fin 3, S p q ∧
  ((i = .inl (ax p) ∧ j = .inl (ax q)) ∨ (i = .inr (ax q) ∧ j = .inr (ax p))))

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (p₀ : Fin R) (ℓ₀ : Fin j ⊕ Fin b) (sₚ sₗ : Bool)
    (haxes : ∀ i : Fin 2, e (.inl i.castSucc) = f (.inr ⟨.inl p₀, i⟩))
    (haxℓ : e (.inl 2) = f (.inr ⟨.inr ℓ₀, 0⟩))
    (hsₚ : ∀ i : Fin 2, ε (e (.inl i.castSucc)) = sₚ)
    (hsₗ : ε (e (.inl 2)) = sₗ)

variable {a y : Fin n → ℝ}
    (hpart : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) a v ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) v)
    (ν : Lemma47SplitBlock R j b → ℂ)

local notation "νₚ" => (if sₚ then -ν (Sum.inl p₀) else ν (Sum.inl p₀))
local notation "νₗ" => (if sₗ then -ν (Sum.inr ℓ₀) else ν (Sum.inr ℓ₀))

variable (φ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hφ : φ.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction a)
    (hBa : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hya : ∀ i j : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) a j)
    (hwallgrade : ∀ i j : Fin 3,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
        (exchangeSignedAxes ε (.inl (e (.inl i)))) =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
        (exchangeSignedAxes ε (.inl (e (.inl j)))))

local notation "N" => lemma47SplitWallNormalizedData a y φ hφ hBa hya
local notation "D" => ((parabolic a).comap (l y).incl)
local notation "χ" => (lemma47AssociatedDeterminantParameters f a ν).pullbackAlong
    (lemma47SplitWallParabolicInclusion a y) (lemma47SplitWallParabolicInclusion_tangent a y φ hφ hBa)
    (lemma47SplitWallParabolicInclusion_adjoint a y φ hφ hBa)
local notation "j₀" => lemma47PlaneLineWallLie e ε y hwallgrade
local notation "jₚ" => associatedPlaneWall_fineLeviInclusion e ε f c p₀ sₚ haxes hsₚ
local notation "hL" => lemma47SplitWallLevi_preservesBracket y

variable (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) (Z : Representations (lemma47SplitLeviPair a))

local notation "Z₀" => lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
local notation "Std" => ((N).parameterFunctor χ hL).obj Z
local notation "ev" => (N).parameterEvaluation hL χ Z

variable
    (E : (lemma47SplitInducingCoefficient f c hc hi aNorm k hk H).V ≃ₗ[ℂ] Z.V)
    (hE : ∀ X v,
      E ((lemma47SplitInducingCoefficient f c hc hi aNorm k hk H).action
        (samePartitionLeviHom (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) a hpart X) v) =
        Z.action X (E v))

local notation "d" => associatedPlaneWallTransportedAction
    e ε f c hc hi p₀ sₚ haxes hsₚ aNorm k hk H Z E

set_option maxHeartbeats 1400000 in
include haxes haxℓ hsₚ hsₗ hwallgrade hE in
/-- The algebraic normalized evaluation on the source plane exchange at
an associated flag, in the full transported coefficient. -/
theorem lemma47AssociatedPlaneWall_parameterEvaluation
    (hwall : ∀ i j : Ax, (w a (σ j) < w a (σ i) ∧ w y (σ i) = w y (σ j)) ↔ Root lo i j)
    (q t : ℝ) (hqt : t < q) (hgrade : ∀ i : Fin 3, w a (axisPos i) = if i = 2 then q else t) :
    HasNormalizedPlaneEvaluation («P» := L y) («L» := L a) (N) hL χ Z
      (fun Y : planeParabolic ↦ j₀ Y.val) (normalizedPlaneInducingAction d νₗ νₚ) := by
  intro Y v
  let X : D := ⟨j₀ Y.val, lemma47PlaneLineWall_parabolic_mem e ε a y hwallgrade q t hqt hgrade Y⟩
  let X₀ := lemma47SplitWallParabolicInclusion a y X
  have hprojection : Z.action ((N).parabolicData.projection X) = d (planeBlock Y) :=
    associatedPlaneWall_projection_action e ε f c hc hi p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ hpart aNorm k hk H Z E hE Y.val X₀ rfl
  have hδ : (N).halfDensity.differential X = parabolicHalfTrace planeNilradicalAdjoint Y :=
    lemma47PlaneLineWall_halfDensity e ε a y φ hφ hBa hya hwall Y X rfl
  have hν : (χ).differential X = νₚ * planeDeterminantCharacter Y + νₗ * planeLine Y :=
    lemma47AssociatedPlaneWall_parameterDifferential e ε f c hc hi p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ hpart ν Y.val X₀.property
  have hscalar : (N).halfDensity.differential X + (χ).differential X =
      (νₚ * planeDeterminantCharacter Y + νₗ * planeLine Y) +
        parabolicHalfTrace planeNilradicalAdjoint Y :=
    (congrArg₂ (fun a₁ a₂ : ℂ ↦ a₁ + a₂) hδ hν).trans (add_comm _ _)
  calc
    _ = Z.action ((N).parabolicData.projection X) (ev v) +
        ((N).halfDensity.differential X + (χ).differential X) • ev v :=
      (N).parameterEvaluation_action hL χ Z X v
    _ = d (planeBlock Y) (ev v) +
        ((νₚ * planeDeterminantCharacter Y + νₗ * planeLine Y) +
          parabolicHalfTrace planeNilradicalAdjoint Y) • ev v :=
      congrArg₂ (fun u z : Z.V ↦ u + z) (LinearMap.congr_fun hprojection (ev v))
        (congrArg (fun t : ℂ ↦ t • ev v) hscalar)
    _ = _ := rfl

set_option maxHeartbeats 1400000 in
include haxes haxℓ hsₚ hsₗ hwallgrade hE in
/-- The algebraic normalized evaluation on the target plane exchange.
The same transported coefficient is used, and the half trace is taken
on the opposite radical. -/
theorem lemma47AssociatedPlaneWall_oppositeParameterEvaluation
    (hwall : ∀ i j : Ax, (w a (σ j) < w a (σ i) ∧ w y (σ i) = w y (σ j)) ↔ Root up i j)
    (q t : ℝ) (hqt : q < t) (hgrade : ∀ i : Fin 3, w a (axisPos i) = if i = 2 then q else t) :
    HasNormalizedPlaneEvaluation («P» := L y) («L» := L a) (N) hL χ Z
      (fun Y : oppositePlaneParabolic ↦ j₀ Y.val) (normalizedOppositePlaneInducingAction d νₗ νₚ) := by
  intro Y v
  let X : D := ⟨j₀ Y.val, lemma47PlaneLineWall_oppositeParabolic_mem e ε a y hwallgrade q t hqt hgrade Y⟩
  let X₀ := lemma47SplitWallParabolicInclusion a y X
  have hprojection : Z.action ((N).parabolicData.projection X) = d (oppositePlaneBlock Y) := by
    rw [oppositePlaneBlock_apply]
    exact associatedPlaneWall_projection_action e ε f c hc hi p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ hpart aNorm k hk H Z E hE Y.val X₀ rfl
  have hδ : (N).halfDensity.differential X = parabolicHalfTrace oppositePlaneNilradicalAdjoint Y :=
    lemma47PlaneLineWall_oppositeHalfDensity e ε a y φ hφ hBa hya hwall Y X rfl
  have ht : oppositePlaneDeterminantCharacter Y = Y.val 0 0 + Y.val 1 1 := by
    change -(-Y.val 0 0 + -Y.val 1 1) = _
    ring
  have hℓ : oppositePlaneLine Y = Y.val 2 2 := by
    change -(-Y.val 2 2) = _
    rw [neg_neg]
  have hν : (χ).differential X = νₚ * oppositePlaneDeterminantCharacter Y + νₗ * oppositePlaneLine Y := by
    rw [ht, hℓ]
    exact lemma47AssociatedPlaneWall_parameterDifferential e ε f c hc hi p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ hpart ν Y.val X₀.property
  have hscalar : (N).halfDensity.differential X + (χ).differential X =
      (νₚ * oppositePlaneDeterminantCharacter Y + νₗ * oppositePlaneLine Y) +
        parabolicHalfTrace oppositePlaneNilradicalAdjoint Y :=
    (congrArg₂ (fun a₁ a₂ : ℂ ↦ a₁ + a₂) hδ hν).trans (add_comm _ _)
  calc
    _ = Z.action ((N).parabolicData.projection X) (ev v) +
        ((N).halfDensity.differential X + (χ).differential X) • ev v :=
      (N).parameterEvaluation_action hL χ Z X v
    _ = d (oppositePlaneBlock Y) (ev v) +
        ((νₚ * oppositePlaneDeterminantCharacter Y + νₗ * oppositePlaneLine Y) +
          parabolicHalfTrace oppositePlaneNilradicalAdjoint Y) • ev v :=
      congrArg₂ (fun u z : Z.V ↦ u + z) (LinearMap.congr_fun hprojection (ev v))
        (congrArg (fun t : ℂ ↦ t • ev v) hscalar)
    _ = _ := rfl

end ClassicalFPP.SectionFour
