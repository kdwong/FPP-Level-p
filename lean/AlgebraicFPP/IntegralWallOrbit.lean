import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralWallEvaluation
import AlgebraicFPP.IntegralFlagLocal
import ClassicalFPP.OrdinaryInductionAffineAction

/-! Restriction to adjacent walls by compact translation. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices

open SectionFour PlaneFlags
open SectionSix.IntegralDatum Langlands.HarishChandra
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    {F : SplitMatrices P R.blockNumber J}
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [ρP : P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]

variable {D : PlaneFlags P M (Fin R.blockNumber → ℂ) R.blockNumber}
    {Z : Representations.{0} M} {k : ℂ}
    (K : ABPTV.CompactRealization A)
    (L : F.BlockIntegrals (R := R) (D.seriesEvaluation Z))
    (hf : FiniteTypeMultiplicities Z.coaction)
    {a : Grade R.blockNumber}
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I
local notation "par" => SignedOrder.line R.exponents (R.movingBlocks I)
local notation "cpt" => K.complexPoints
local notation "M₀" => D.member Z (ν) (ξ)
local notation "V₀" => D.compactPictures Z (ν) (ξ) hf
local notation "W₀" τ:arg => (V₀).coordinates (κ := cpt) (δ := typeAt (cpt) τ)
  (fun b ↦ finite_at_compact_points K _ (D.finite Z (ν) (ξ) hf origin b) τ)
local notation "A₁" => D.onLine Z (ν) (ξ) L.family
local notation "rt" => (L.on_ray (D := D) (Z := Z) I).restrict zero_lt_one
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700


open Representation
local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → Fin R.blockNumber)
variable (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace)


variable {ι : Type} (w : Basis ι ℂ Z.V)

def BlockIntegrals.wallValues : Prop :=
  ∀ (y : Fin R.blockNumber → ℝ) a b, Adjacent a b → ∀ i j, Crosses a b i j →
  ∀ h : F.BlockCone (R := R) (R.determinantParameter y) a b,
    WallEvaluations (R := R) w (D.seriesEvaluation Z (R.determinantParameter y) a) α ρ
      ((pointRepresentation (D.series Z (R.determinantParameter y) a).coaction).comp (cpt))
      (Representations.linearMap (L.op (R.determinantParameter y) a b h))
      (Wall.valueAt (R := R) i j) (Wall.valueAt (R := R) i j y)


theorem BlockIntegrals.wallValues.local_action
    (H : L.wallValues (D := D) (Z := Z) K α ρ w) :
    L.Local (D := D) (Z := Z) K α ρ := by
  intro y a b hab i j hij h
  exact (H y a b hab i j hij h).restrictions
    ((D.flag a).parameterEvaluation_separating_compact_translates P.preservesBracket Z
      (D.meets a).1 K.complexPoints K.separating
      ((D.split a).character (R.determinantParameter y)))

#print axioms BlockIntegrals.wallValues.local_action
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
