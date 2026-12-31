import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCollectedOrder
import AlgebraicFPP.PlaneBothRestrictions

/-! Integral comparison in the zero block and in the grouped positive blocks. -/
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

/-- Naturality of the integral in the common zero factor, followed by
restriction in stages through the centralizer of the parameter. -/
def OrderedIntegrals : Prop :=
  ∀ (t : Ray) (d : Grade r), Dominant (y t) d → Sorts x (I₀) t d a →
  ∀ [_ps : (rG (F.H (y t))).Presentation] (Y : T.Collected Z hf hs t d)
    (ha : B₁.regular t d a) (hb : B₁.regular t d (opposite d)),
    Y.L.Natural (B₁.operator t d a ha) ∧
      Nonempty (Y.L.OppositeIntegral Y.O Y.J' Y.χ E (y t) Y.stages
        (B₁.operator t d (opposite d) hb))

/-- Only the zero induction from the stationary Levi to the grouped
Levi is at issue here. The positive parameter has already descended. -/
def RelativeSimple (μ : CompactType A) : Prop :=
  ∀ (t : Ray) (d : Grade r), Dominant (y t) d → Sorts x (I₀) t d a →
  ∀ [ps : (rG (F.H (y t))).Presentation] (Y : T.Collected Z hf hs t d)
    (V : Representations.{0} (N₀).M) (i : V ⟶ (N₀).Z) (p : (N₀).Z ⟶ V),
    V.IsIrreducible → i ≫ p = 𝟙 V →
    E.IsLowest (Y.L.induction.obj V).coaction μ →
      ((Y.J'.parameterFunctor (zeroTwist Y.J') ps.preservesBracket).obj V).IsIrreducible
include K hr P₀ in
theorem all_orders {μ : CompactType A}
    (reg : ∀ t d u, Forward (y t) d u → B₁.regular t d u)
    (hg : T.RelativeSimple Z hf hs E μ)
    (hi : T.OrderedIntegrals Z hf hs E B₁)
    (t : Ray) (d : Grade r) [ps : (rG (F.H (y t))).Presentation]
    (hd : Dominant (y t) d) (ho : Sorts x (I₀) t d a) :
    ∃ L : (N₀).OtherOrder ((tM) t d), ∀ (V : Representations.{0} (N₀).M)
        (i : V ⟶ (N₀).Z) (p : (N₀).Z ⟶ V),
        V.IsIrreducible → i ≫ p = 𝟙 V →
        E.IsLowest (L.induction.obj V).coaction μ →
        L.Restricts i p (B₁.operator t d a (reg t d a (hd.forward a))) ∧
        L.PositiveRestriction i E (B₁.operator t d (opposite d)
          (reg t _ _ (hd.forward _))) := by
  let Y := Classical.choice (T.collect_order Z hf hs K hr P₀ t d hd ho)
  exact ⟨Y.L,Y.L.both_restrictions Y.O Y.J' Y.χ (he := Y.stages)
    (line_nonneg P₀ t) hd (hi t d hd ho Y _ _) (hg t d hd ho Y)⟩

#print axioms all_orders
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
