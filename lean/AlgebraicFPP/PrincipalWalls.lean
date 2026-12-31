import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalRegularLines
import AlgebraicFPP.SpinMinimalWalls

noncomputable section
open CategoryTheory Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {c : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P c J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

open SectionFour SectionSeven
variable [P.pairCoordinates.Presentation] {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {N : GKCoordinates B m} [N.Presentation] {Z : Representations.{0} N}
  {D : PlaneFlags P N (Fin c → ℂ) c}
  {F} (L : F.ClosedIntegrals (D.seriesEvaluation Z))
  {ν ξ : Dual ℂ (Fin c → ℂ)} {e : Ray → Fin c → ℝ} {k : ℝ}

open PlaneFlags

open Langlands.LinearAlgebraicGroups Representation
variable {d : ℕ} (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

local notation "Ix" => Fin c ⊕ Fin c
local notation "ax" => (Sum.elim id id : Ix → Fin c)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

def FineValues (a b : Grade c) (i j : Ix) (y : Fin c → ℝ) (η : Dual ℂ (Fin c → ℂ))
    (T : D.series Z η a ⟶ D.series Z η b) : Prop :=
    (ax i ≠ ax j → ∃ (p : Pl (c+d)) (q : Pl c),
      NormalizedExchange (P := P) (exchangeAngularElement U P p q)
        (w y j - w y i) (D.seriesEvaluation Z η a) (D.seriesEvaluation Z η b) T) ∧
    (ax i = ax j → 0 < d → ∃ p : Pl (c+d), ∀ z, HalfAngular z →
      ∃ l : Z.V ≃ₗ[ℂ] Z.V, ∀ v, (D.series Z η a).action
          (Complex.I • P.inclusion (U (.inl p))) v = z • v →
        l (D.seriesEvaluation Z η b (Representations.linearMap T v)) = D.seriesEvaluation Z η a v)

/-- Rank-one normalization in the two compact rotation groups.
There is no condition at a missing short root. -/
def ClosedIntegrals.Rotations : Prop :=
  ∀ (y : Fin c → ℝ) a b, Adjacent a b → ∀ i j, Crosses a b i j →
  ∀ h : F.ClosedCone (parameter 1 y) a b,
    FineValues (P := P) (D := D) (Z := Z) U a b i j y (parameter 1 y)
      (L.op (parameter 1 y) a b h)

theorem ClosedIntegrals.Rotations.at_character
    (H : L.Rotations U) (y : Fin c → ℝ) (a b : Grade c) (hab : Adjacent a b)
    (i j : Ix) (hij : Crosses a b i j)
    (η : Dual ℂ (Fin c → ℂ)) (he : η = parameter 1 y)
    (h : F.ClosedCone η a b) :
    FineValues (P := P) (D := D) (Z := Z) U a b i j y η (L.op η a b h) := by
  subst η
  exact H y a b hab i j hij h

variable (x : Fin c → ℝ) (I : Finset (Fin c))
local notation "ν₀" => parameter 1 x
local notation "ξ₀" => parameter 1 (slope I)
local notation "fam" => D.onLine Z ν₀ ξ₀ L.family
local notation "par" => SignedOrder.line x I

theorem ClosedIntegrals.angles
    (hZ : FiniteTypeMultiplicities Z.coaction)
    (H : L.Rotations U)
    (h₀ : d = 0 → ∀ a b : Grade c, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, F.ClosedCone η b a)
    (reg : ∀ t a b, Forward (par t) a b → (fam).regular t a b) :
    OrdinaryVariation.OnLowestCircles (D.variation Z ν₀ ξ₀ hZ) U
      (e := par) (fam) reg := by
  intro t a b h hab i j hij
  have hr := H.at_character L U ((par) t) a b hab i j hij _ (parameter_motion 1 x I t)
    (reg t a b h)
  exact ⟨hr.1,hr.2,fun he hd ↦ h₀ hd a b hab i j hij he _⟩

#print axioms ClosedIntegrals.angles
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
