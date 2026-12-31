import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrderedIntegrals
import AlgebraicFPP.PlaneStationarySimple
import AlgebraicFPP.PlaneCoupledBlocks

/-! Separation of the case of an actual positive collision. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 475000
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

  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable {F : SplitMatrices P r J}

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  {D : PlaneFlags P M U r} {ν ξ : Dual ℂ U}
local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)
local notation "z₀" => face x a

open Representations SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

namespace CommonInner
local notation "L₀" => splitLevi P (F.H (face x a))
variable {k : ℂ} [pL : (splitLevi P (F.H (face x a))).Presentation]
    (T : CommonInner F (rationalStabilizerRestriction P.adjoint (F.H (face x a))) k
      D ν ξ (splitLevi P (F.H (face x a))) a x (moving l x h))
    (Z : Representations.{0} M)
local notation "J₀" => (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z

variable (hf : FiniteDimensional ℂ
      ((T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z ⟶
       (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z))
    (hs : ∀ {V : Representations.{0} (splitLevi P (F.H (face x a)))}
      (f : V ⟶ (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z),
      Function.Injective (linearMap f) →
      ∃ p : (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z ⟶ V, f ≫ p = 𝟙 V)


variable (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal)

local notation "N₀" => T.stage Z hf hs
local notation "y" => SignedOrder.line x (I₀)
variable (P₀ : Planes m l x h)

local notation "tM" => D.member Z ν ξ
local notation "tC" => rationalStabilizerRestriction P.adjoint
local notation "rG" => splitLevi P


variable (E : CompactWeightData P) (B₁ : AlgebraicKnappSteinFamily (D.member Z ν ξ))


/-- The only tensor constructions needed are on the positive planes,
and then only in the presence of a genuine equality of exponents. -/
def PositiveBlocks (μ : CompactType A) : Prop :=
  ∀ (t : Ray) (d : Grade r), Dominant (y t) d → Sorts x (I₀) t d a →
  PositiveCollision (y t) →
  ∀ [_ps : (rG (F.H (y t))).Presentation] (Y : T.Collected Z hf hs t d)
    (V : Representations.{0} (N₀).M) (i : V ⟶ (N₀).Z) (p : (N₀).Z ⟶ V),
    V.IsIrreducible → i ≫ p = 𝟙 V →
    E.IsLowest (Y.L.induction.obj V).coaction μ →
    ∃ n : ℕ, ∃ b : Fin n ≃ {i // 0 < y t i},
      ParityTensor.CoupledBlocks Y.J' V (fun i ↦ l (b i).val) (fun i ↦ y t (b i).val)

include P₀ in
theorem simple_of_blocks {μ : CompactType A}
    (H : T.PositiveBlocks Z hf hs E μ) :
    T.RelativeSimple Z hf hs E μ := by
  intro t d hd ho ps Y V i p hu hip hw
  by_cases ht : PositiveCollision (y t)
  · obtain ⟨n,b,hb⟩ := H t d hd ho ht Y V i p hu hip hw
    exact hb.irreducible ps.preservesBracket Y.R.inner Y.onto (fun j ↦ (P₀.degrees (b j).val).1) hu
  exact Y.simple_of_distinct P₀ ht V hu

#print axioms simple_of_blocks
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
