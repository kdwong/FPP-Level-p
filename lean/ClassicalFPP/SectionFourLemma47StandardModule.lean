import ClassicalFPP.SectionFourLemma47PlanePair
import ClassicalFPP.SectionFourLemma47ResidualPair
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.SectionFourLemma47Reciprocity
import ClassicalFPP.PairRationalTensor

/-! The inducing coefficient and normalized standard module of the enlarged datum. -/

noncomputable section

open LieAlgebra CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- The nonzero split blocks, indexed by the planes, the lines of
parity $A$, and the lines of parity $A-1$, respectively. -/
abbrev Lemma47SplitBlock (R j b : ℕ) := Fin R ⊕ (Fin j ⊕ Fin b)

/-- Coordinate labels on a nonzero block of the enlarged datum. -/
abbrev lemma47SplitBlockAxes {R j b : ℕ} : Lemma47SplitBlock R j b → Type
  | .inl _ => Fin 2
  | .inr _ => Fin 1

instance {R j b : ℕ} (x : Lemma47SplitBlock R j b) : Fintype (lemma47SplitBlockAxes x) :=
  match x with
  | .inl _ => inferInstanceAs (Fintype (Fin 2))
  | .inr _ => inferInstanceAs (Fintype (Fin 1))

instance {R j b : ℕ} (x : Lemma47SplitBlock R j b) : DecidableEq (lemma47SplitBlockAxes x) :=
  match x with
  | .inl _ => inferInstanceAs (DecidableEq (Fin 2))
  | .inr _ => inferInstanceAs (DecidableEq (Fin 1))

variable {n m R j b : ℕ}
  (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ x, 0 < d x) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d
local notation "G" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => lemma47SplitLeviPair w
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "C" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "K" => originalSymplecticCartanPair n
local notation "M" => (originalSymplecticCartanPair m).pairCoordinates
local notation "D" => lemma47SplitNormalizedData w

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The discrete coefficient attached to an individual plane. -/
abbrev lemma47SplitInducingPlane (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (i : Fin R) : Representations (L) :=
  lemma47SplitDiscretePlaneModule (@lemma47SplitBlockAxes R j b)
    e d hd he (.inl i) (Equiv.refl (Fin 2)) (k i) (hk i)

/-- The coefficient of a line, with its prescribed parity. -/
abbrev lemma47SplitInducingLine (A : ℕ) (i : Fin j ⊕ Fin b) : Representations (L) :=
  pairCharacterTwist
    (lemma47SplitLineParity (@lemma47SplitBlockAxes R j b) e d hd he (.inr i)
      (Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i))
    (Representations.trivialCoefficients (L) (ModuleCat.of ℂ ℂ))

/-- Without its continuous determinant parameters, the inducing
coefficient is the tensor of the discrete planes, parity lines, and
the residual module. -/
def lemma47SplitInducingCoefficient (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (M)) : Representations (L) :=
  (List.ofFn (lemma47SplitInducingPlane e d hd he k hk)).foldr
    Representations.rationalTensorProduct
    ((List.ofFn (fun i : Fin j ↦ lemma47SplitInducingLine e d hd he A (.inl i))).foldr
      Representations.rationalTensorProduct
      ((List.ofFn (fun i : Fin b ↦ lemma47SplitInducingLine e d hd he A (.inr i))).foldr
        Representations.rationalTensorProduct
        (lemma47SplitResidualModule (@lemma47SplitBlockAxes R j b) e d hd he (Equiv.refl (Fin m)) H)))

/-- The actual normalized ordinary induction for the enlarged split
flag, with all continuous determinant parameters. -/
abbrev lemma47SplitStandardModule (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (M)) (t : Lemma47SplitBlock R j b → ℂ) : Representations (K).pairCoordinates :=
  ((D).parameterFunctor (lemma47SplitDeterminantParameters w d t) (K).preservesBracket).obj
    (lemma47SplitInducingCoefficient e d hd he A k hk H)

/-- Restriction to the compact stabilizer does not depend on the continuous
characters. The axes need not be ordered. -/
abbrev lemma47SplitDeterminant_finrank (x : Fin n → ℝ) {J : Type} [Fintype J]
    (a : J → ℝ) (t : J → ℂ) :=
  lemma47SplitParameterEvaluation_finrank x (lemma47SplitDeterminantParameters x a t)
    (congrArg (fun z : GroupLike ℂ (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x) ↦ z.val)
      (lemma47SplitDeterminantParameters_value x a t))

attribute [local irreducible] lemma47SplitInducingCoefficient

/-- Frobenius reciprocity for the enlarged inducing coefficient with
its prescribed plane, line, and residual factors. -/
abbrev lemma47SplitStandardModule_finrank (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (M)) (t : Lemma47SplitBlock R j b → ℂ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ C V) :=
  lemma47SplitDeterminant_finrank w d t
    (lemma47SplitInducingCoefficient e d hd he A k hk H) c

end ClassicalFPP.SectionFour
