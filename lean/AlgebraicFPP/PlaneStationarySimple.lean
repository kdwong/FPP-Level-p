import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCollectedOrder
import AlgebraicFPP.PlaneSameCompact
import AlgebraicFPP.PlaneEqualStabilizers
import AlgebraicFPP.PlanePositiveCollision

/-! Induction within a chamber with distinct positive exponents. -/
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

variable (t : Ray) (d : Grade r)
    [pr : (splitLevi P (F.H (SignedOrder.line x (moving l x h) t))).Presentation]


variable {T Z hf hs t d}
namespace Collected

include P₀ in
theorem unchanged (Y : T.Collected Z hf hs t d)
    (hn : ¬ PositiveCollision (y t)) :
    Function.Bijective Y.J'.parabolicData.compact.coordinate := by
  refine ⟨F.equal_stabilizers (z₀) (y t) (retained_order P₀ t hn a)
    Y.J'.parabolicData.compact.coordinate ?_,Y.onto⟩
  exact (congrArg Y.J'.parabolicData.compact.coordinate.comp Y.outer.compact.symm).trans
    (Y.R.restrict.trans Y.flag.compact)

include P₀ in
theorem simple_of_distinct (Y : T.Collected Z hf hs t d)
    (hn : ¬ PositiveCollision (y t)) (V : Representations.{0} (L₀))
    (hV : V.IsIrreducible) :
    ((Y.J'.parameterFunctor (zeroTwist Y.J') pr.preservesBracket).obj V).IsIrreducible :=
  ParityTensor.same_compact Y.J' pr.preservesBracket (zeroTwist Y.J') V
    rfl Y.R.inner (Y.unchanged P₀ hn) (Y.flag.inner_surjective Y.R) hV

#print axioms simple_of_distinct
end Collected
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
