import ClassicalFPP.SectionFiveQuaternionicOrdinaryParameters
import ClassicalFPP.SymmetricHomogeneousFinite
import ClassicalFPP.PairTrivialCoefficients

/-! Finite symmetric coefficients on the actual quaternionic ordinary Levi. -/

noncomputable section
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "Q" => quaternionicResidualOrdinaryParabolicPair s m d
local notation "π" => quaternionicResidualOrdinaryLeviProjection s m d

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The degree-$k$ symmetric coefficient of the actual defining
two-dimensional quaternionic line module. -/
def quaternionicResidualOrdinarySymmetricLine (i : Fin s) (k : ℕ) : Representations M :=
  Representations.symmetricHomogeneous
    (quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)) k

instance quaternionicResidualOrdinarySymmetricLine_finite (i : Fin s) (k : ℕ) :
    FiniteDimensional ℂ (quaternionicResidualOrdinarySymmetricLine s m i k).V :=
  Representations.symmetricHomogeneous_finite _ k

/-- The tensor of the actual homogeneous line coefficients, with the
trivial residual coefficient, before the continuous parameter twist. -/
def quaternionicResidualOrdinarySymmetricCoefficient (lam : Fin s → ℕ) : Representations M :=
  (List.ofFn (fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i))).foldr
    Representations.rationalTensorProduct (Representations.trivialCoefficients M (ModuleCat.of ℂ ℂ))

private theorem finite_rationalTensorFold
    {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A l} [P.Presentation] (Xs : List (Representations.{0} P)) (Z : Representations.{0} P)
    [FiniteDimensional ℂ Z.V] (h : ∀ X ∈ Xs, FiniteDimensional ℂ X.V) :
    FiniteDimensional ℂ (Xs.foldr Representations.rationalTensorProduct Z).V := by
  induction Xs with
  | nil => change FiniteDimensional ℂ Z.V; infer_instance
  | cons X Xs ih =>
    letI := h X (List.mem_cons_self ..)
    letI := ih (fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))
    exact inferInstanceAs
      (FiniteDimensional ℂ (X.V ⊗[ℂ] (Xs.foldr Representations.rationalTensorProduct Z).V))

instance quaternionicResidualOrdinarySymmetricCoefficient_finite (lam : Fin s → ℕ) :
    FiniteDimensional ℂ (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V := by
  letI : FiniteDimensional ℂ (Representations.trivialCoefficients M (ModuleCat.of ℂ ℂ)).V :=
    inferInstanceAs (FiniteDimensional ℂ ℂ)
  apply finite_rationalTensorFold
  intro X hX
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
  exact quaternionicResidualOrdinarySymmetricLine_finite s m i (lam i)

/-- The continuous trace parameter compensating for the scalar degree
of the algebraic symmetric power. -/
def quaternionicResidualOrdinarySymmetricParameters
    (lam : Fin s → ℕ) (x : Fin s → ℝ) : PairCharacter Q :=
  quaternionicResidualOrdinaryParameters s m (fun i ↦ x i - (lam i : ℝ) / 2)

theorem quaternionicResidualOrdinarySymmetricParameters_value
    (lam : Fin s → ℕ) (x : Fin s → ℝ) :
    (quaternionicResidualOrdinarySymmetricParameters s m lam x).value = 1 := rfl

theorem quaternionicResidualOrdinarySymmetricParameters_differential
    (lam : Fin s → ℕ) (x : Fin s → ℝ)
    (X : quaternionicResidualOrdinaryParabolic s m d) :
    (quaternionicResidualOrdinarySymmetricParameters s m lam x).differential X =
      ∑ i, ((x i - (lam i : ℝ) / 2 : ℝ) : ℂ) *
        quaternionicResidualRegularFibreTrace s m i ((π) X) :=
  quaternionicResidualOrdinaryParameters_differential s m _ X

end ClassicalFPP.SectionFive
