import ClassicalFPP.OrdinaryConjugateParabolicData
import ClassicalFPP.CartanPointInducingCompact
import ClassicalFPP.SectionFourOriginalCartanPoint
import ClassicalFPP.SectionFourCompactPointsEquivalence
import ClassicalFPP.SplitAdjointParabolic
import ClassicalFPP.CartanCompactKillingForm

/-! The compact conjugation used to identify the target of the symplectic
long Knapp–Stein operator. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open CategoryTheory Matrix LieAlgebra ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

open OrdinaryInduction

/-- Evaluation on an ordinary module determines the comparison with its conjugate. -/
def OppositeInductionComparison
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : PairCoordinates A g} {L : PairCoordinates B l}
    (N N' : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z : GKModule.{0} L)
    (k : WithConv (A →ₐ[ℂ] ℂ)) : Prop :=
  let S := (N.parameterFunctor χ hP).obj Z
  let S' := (N'.parameterFunctor χ' hP).obj Z
  ∃ E : S ≅ S', (N'.parameterEvaluation hP χ' Z).comp (GKModule.linearMap E.hom) =
    (N.parameterEvaluation hP χ Z).comp (atPoint k.ofConv S.coaction)

private theorem oppositeInductionComparison_of_conjugacy
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : PairCoordinates A g} {L : PairCoordinates B l}
    (N : NormalizedData P L) (D' : LieSubalgebra ℂ g)
    (p : D' ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
    (hp : ∀ x : D', θ x.val = (p x).val)
    (hk : ∀ t : AlgebraicGroupLieAlgebra ℂ B,
      θ (N.parabolicData.ambientPair.inclusion t) = N.parabolicData.ambientPair.inclusion t)
    (ha : (θ.toLinearEquiv.toLinearMap.rTensor B).comp
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B) =
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B).comp θ.toLinearEquiv.toLinearMap)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : GKModule.{0} L)
    (hA : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk₀ : ∀ q, k * q = q * k) (hkθ : ∀ x, atPoint k.ofConv P.adjoint x = θ x)
    (hχ : (χ.value : B) = 1) :
    OppositeInductionComparison N (N.conjugateParabolic D' p θ hθ hp hk ha)
      hP χ (N.conjugateParameter D' p χ) Z k :=
  N.exists_parameterIso_conjugate D' p θ hθ hp hk ha hP χ Z hA k hk₀ hkθ hχ

attribute [local instance] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local reducible] originalSymplecticCartanPair

private local instance oppositeRealKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance oppositeComplexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable (n : ℕ)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => originalSymplecticCartanPair n
local notation "K" => symplecticComplexCompact (I := Fin n)
local notation "J" => Matrix.J (Fin n) ℂ
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

/-- The Cartan compact point sends the opposite ordinary parabolic to
the ordinary parabolic of the noncompact grading. -/
def originalCartanOppositeParabolicEquiv (H : g)
    (hH : complexificationLieEquiv ((P).theta) H = -H) :
    nonnegativeAdjointSubalgebra (-H) ≃ₗ⁅ℂ⁆ nonnegativeAdjointSubalgebra H :=
  (complexificationLieEquiv (P).theta).ofSubalgebras
    (nonnegativeAdjointSubalgebra (-H)) (nonnegativeAdjointSubalgebra H) (by
    rw [map_nonnegativeAdjoint_eq, map_neg, hH, neg_neg])

@[simp] theorem originalCartanOppositeParabolicEquiv_val (H : g)
    (hH : complexificationLieEquiv (P).theta H = -H)
    (X : nonnegativeAdjointSubalgebra (-H)) :
    (originalCartanOppositeParabolicEquiv n H hH X).val =
      complexificationLieEquiv (P).theta X.val := rfl

open OrdinaryInduction

section ConjugateData

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : PairCoordinates B l}

local notation "θ" => complexificationLieEquiv (P).theta

private theorem originalCartanComplexified_involutive : Function.Involutive θ := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    rw [complexificationLieEquiv_tmul, complexificationLieEquiv_tmul]
    exact congrArg ((z : ℂ) ⊗ₜ[ℝ] ·) (symplecticNegativeTranspose_involutive n x)

/-- Cartan transport between the opposite and original parabolic Lie algebras. -/
def originalOrdinaryOppositeEquiv
    (N : NormalizedData (P).pairCoordinates L) (H : g)
    (hH : complexificationLieEquiv (P).theta H = -H)
    (hN : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H) :
    nonnegativeAdjointSubalgebra (-H) ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic :=
  (originalCartanOppositeParabolicEquiv n H hH).trans
    (LieEquiv.ofEq (nonnegativeAdjointSubalgebra H) N.parabolicData.parabolic
      (congrArg (fun d : LieSubalgebra ℂ g ↦ (d : Set g)) hN.symm))

theorem originalOrdinaryOppositeEquiv_val
    (N : NormalizedData (P).pairCoordinates L) (H : g)
    (hH : complexificationLieEquiv (P).theta H = -H)
    (hN : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H)
    (x : nonnegativeAdjointSubalgebra (-H)) :
    complexificationLieEquiv (P).theta x.val =
      (originalOrdinaryOppositeEquiv n N H hH hN x).val := rfl

private theorem originalOrdinaryOpposite_fixed (N : NormalizedData (P).pairCoordinates L) :
    SRV.FixedInducingCompact («A» := A) (B := B) (h := g)
      («K» := (P).pairCoordinates) (K' := N.parabolicData.ambientPair) N.parabolicData.compact θ :=
  cartanInvolution_fixedInducingCompact
    (A₀ := (compactSymplecticCoordinateAlgebra n : Type))
    (g₀ := LieAlgebra.Symplectic.sp (Fin n) ℝ) (B := B) (P₁ := N.parabolicData.ambientPair)
    (P) N.parabolicData.compact (originalCartanCompactPoint n) (compactCoordinateAlgebraicPointsSeparate n)
    (originalCartanCompactPoint_central n) (originalCartanCompactPoint_adjoint n)

/-- Normalized ordinary induction on the parabolic with grading `-H`,
with its compact restriction, Levi projection, and density transported
from the prescribed parabolic of grading `H`. -/
def originalOrdinaryOppositeData
    (N : NormalizedData (P).pairCoordinates L) (H : g)
    (hH : complexificationLieEquiv (P).theta H = -H)
    (hN : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H) :
    NormalizedData (P).pairCoordinates L := by
  let hfix := originalOrdinaryOpposite_fixed n N
  exact N.conjugateParabolic (nonnegativeAdjointSubalgebra (-H))
    (originalOrdinaryOppositeEquiv n N H hH hN) (complexificationLieEquiv (P).theta)
    (originalCartanComplexified_involutive n) (originalOrdinaryOppositeEquiv_val n N H hH hN)
    hfix.inclusion hfix.adjoint

/-- A parameter of the prescribed ordinary parabolic transported to
the Cartan-conjugate parabolic. -/
def originalOrdinaryOppositeParameter
    (N : NormalizedData (P).pairCoordinates L) (H : g)
    (hH : complexificationLieEquiv (P).theta H = -H)
    (hN : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H)
    (χ : PairCharacter N.parabolicData.parabolicPair) :
    PairCharacter (originalOrdinaryOppositeData (B := B) (l := l) (L := L) n N H hH hN).parabolicData.parabolicPair :=
  N.conjugateParameter (nonnegativeAdjointSubalgebra (-H))
    (originalOrdinaryOppositeEquiv n N H hH hN) χ

theorem originalOrdinaryOppositeParameter_differential
    (N : NormalizedData (P).pairCoordinates L) (H : g)
    (hH : complexificationLieEquiv (P).theta H = -H)
    (hN : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (X : nonnegativeAdjointSubalgebra (-H)) :
    (originalOrdinaryOppositeParameter n N H hH hN χ).differential X =
      χ.differential (originalOrdinaryOppositeEquiv n N H hH hN X) := rfl

set_option maxHeartbeats 250000 in
set_option cleanup.letToHave false in
/-- The comparison for the actual normalized module on the opposite
parabolic, with its specified evaluation. -/
theorem originalOrdinaryOppositeData_exists_iso
    (N : NormalizedData (P).pairCoordinates L) (H : g)
    (hH : complexificationLieEquiv (P).theta H = -H)
    (hN : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : GKModule.{0} L) (hχ : (χ.value : B) = 1) :
    OppositeInductionComparison N (originalOrdinaryOppositeData n N H hH hN)
      (P).preservesBracket χ (originalOrdinaryOppositeParameter n N H hH hN χ)
      Z (originalCartanCompactPoint n) := by
  let hfix := originalOrdinaryOpposite_fixed n N
  have hIso := oppositeInductionComparison_of_conjugacy
    («A» := A) (B := B) («g» := g) (l := l) («P» := (P).pairCoordinates) (L := L) N
    (nonnegativeAdjointSubalgebra (-H)) (originalOrdinaryOppositeEquiv n N H hH hN) θ
    (originalCartanComplexified_involutive n) (originalOrdinaryOppositeEquiv_val n N H hH hN)
    hfix.inclusion hfix.adjoint (P).preservesBracket χ Z
    (compactCoordinateAlgebraicPointsSeparate n) (originalCartanCompactPoint n)
    (originalCartanCompactPoint_central n) (originalCartanCompactPoint_adjoint n) hχ
  delta originalOrdinaryOppositeParameter originalOrdinaryOppositeData
  exact hIso

end ConjugateData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ordinary induced modules for opposite parabolics are identified by
the original compact Cartan point once their normalized coefficient
differentials and compact coactions are identified. The equation records
the induced map on the specified parabolic evaluations. -/
theorem exists_originalOrdinaryOppositeIso
    {B l l' : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    [LieRing l'] [LieAlgebra ℂ l'] {L : PairCoordinates B l} {L' : PairCoordinates B l'}
    (N : NormalizedData (P).pairCoordinates L) (N' : NormalizedData (P).pairCoordinates L')
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : GKModule.{0} L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z' : GKModule.{0} L')
    (hr : N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap =
      N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hp : ∀ x, complexificationLieEquiv (P).theta x.val = (p x).val)
    (U : Z.V ≃ₗ[ℂ] Z'.V)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hUc : Z'.coact.comp U.toLinearMap = (U.toLinearMap.rTensor B).comp Z.coact)
    (hZ : ∀ x z, U (Z.action (N.parabolicData.projection (p x)) z) =
      Z'.action (N'.parabolicData.projection x) (U z))
    (hD : ∀ x, N.halfDensity.differential (p x) + χ.differential (p x) =
      N'.halfDensity.differential x + χ'.differential x) :
    let hP := (P).preservesBracket
    let S := (N.parameterFunctor χ hP).obj Z
    let S' := (N'.parameterFunctor χ' hP).obj Z'
    ∃ E : S ≅ S', (N'.parameterEvaluation hP χ' Z').comp (GKModule.linearMap E.hom) =
      U.toLinearMap.comp ((N.parameterEvaluation hP χ Z).comp
        (atPoint (originalCartanCompactPoint n).ofConv S.coaction)) := by
  intro hP S S'
  apply N.exists_parameterIso_of_central_conjugacy
    («A» := A) (B := B) («g» := g) (l := l) (l' := l')
    («P» := (P).pairCoordinates) (L := L) (L' := L') N' hP χ Z χ' Z'
    (compactCoordinateAlgebraicPointsSeparate n) (originalCartanCompactPoint n)
    (originalCartanCompactPoint_central n) hr p
    (fun x ↦ (originalCartanCompactPoint_adjoint n x.val).trans (hp x)) U
  · intro x z
    have hs := N.parameterFibre_action («A» := A) (B := B) («g» := g) (l := l)
      («P» := (P).pairCoordinates) (L := L) χ Z (p x) z
    have ht := N'.parameterFibre_action («A» := A) (B := B) («g» := g) (l := l')
      («P» := (P).pairCoordinates) (L := L') χ' Z' x (U z)
    exact (congrArg (fun w : Z.V ↦ U w) hs).trans
      ((map_add U _ _).trans
        ((congrArg₂ (fun a b : Z'.V ↦ a + b) (hZ x z)
          ((map_smul U _ _).trans (congrArg (fun a : ℂ ↦ a • U z) (hD x)))).trans ht.symm))
  · have h₁ := congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦
        (U.toLinearMap.rTensor B).comp d.coact) (N.parameterFibre_coaction_eq («A» := A) (B := B) («g» := g) (l := l) («P» := (P).pairCoordinates) (L := L) χ Z hχ)
    have h₂ := congrArg (fun d : TauCeti.Comodule ℂ B Z'.V ↦
        d.coact.comp U.toLinearMap) (N'.parameterFibre_coaction_eq («A» := A) (B := B) («g» := g) (l := l') («P» := (P).pairCoordinates) (L := L') χ' Z' hχ')
    exact h₂.trans (hUc.trans h₁.symm)

end ClassicalFPP.SectionFour
