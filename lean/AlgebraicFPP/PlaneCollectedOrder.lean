import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrderedBlocks
import AlgebraicFPP.PlaneSortedEvaluation
import AlgebraicFPP.PlanePositiveOrdered

/-! Integral comparison in the zero block and in the grouped positive blocks. -/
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

/-- The parabolic which first retains the stationary zero coordinates
and then collects all equal positive coordinates. -/
structure Collected where
  L : (N₀).OtherOrder ((tM) t d)
  flag : IsFlag (L := L₀) P (tC (F.H (z₀))) (F.H (face (y t) d)) L.data
  norm : T.Normalized Z hf hs t d L
  fine : FlagRefinement (D.flag d) L.data T.I
  exponent : ∀ X, L.χ.differential X = k * κ (F.H (y t)) X.val
  O : NormalizedData P.pairCoordinates (rG (F.H (y t)))
  J' : NormalizedData (rG (F.H (y t))) (L₀)
  R : FlagRefinement L.data O J'
  χ : PairCharacter O.parabolicData.parabolicPair
  outer : IsFlag P (tC (F.H (y t))) (F.H (y t)) O
  trivial : χ.value.val = 1
  parameter : ∀ X, χ.differential X = k * κ (F.H (y t)) X.val
  agree : ∀ X, χ.differential (R.inc X) = L.χ.differential X
  inner : J'.parabolicData.parabolic = L.data.parabolicData.parabolic.comap
    (SRV.elementCentralizer (F.H (y t))).incl
  onto : Function.Surjective J'.parabolicData.compact.coordinate

include K hr P₀ in
theorem collect_order (hd : Dominant (y t) d) (ho : Sorts x (I₀) t d a) :
    Nonempty (T.Collected Z hf hs t d) := by
  obtain ⟨L,hL,h₀,⟨h₁⟩,hl⟩ := T.sorted_normalized Z hf hs t d hd ho
  obtain ⟨O,J',R,χ,hO,hχ,hx,ha,hi,hv'⟩ := F.collect_parameter (y t) K hr hL hd
    (rationalStabilizerRestriction_surjective _ _)
    (F.fixes_centre (z₀) _ (fun p q ↦ (face_fixed P₀ t a d p q).mp)) k L.χ hl
  exact ⟨⟨L,hL,h₀,h₁,hl,O,J',R,χ,hO,hχ,hx,ha,hi,hv'⟩⟩

variable {T Z hf hs t d}
theorem Collected.stages (Y : T.Collected Z hf hs t d)
    (V : Representations.{0} (L₀)) :
    Y.O.StagedEvaluation Y.J' P.preservesBracket pr.preservesBracket Y.χ
      (zeroTwist Y.J') V Y.L.data Y.L.χ :=
  Y.R.induction P.preservesBracket pr.preservesBracket V Y.L.χ Y.χ Y.L.trivial Y.trivial Y.agree

#print axioms collect_order
#print axioms Collected.stages
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
