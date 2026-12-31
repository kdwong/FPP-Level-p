import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSortedInduction

/-! The compact restriction on the fixed face of the mixed ray. -/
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
include K hr P₀ in
/-- One sorted realization works for every summand, with the same
outer parameter and the same evaluation comparison. -/
theorem ordered_blocks
    (t : Ray) (d : Grade r) (hd : Dominant (y t) d)
    (ho : Sorts x (I₀) t d a)
    [pr : (splitLevi P (F.H (y t))).Presentation] :
    ∃ (L : (N₀).OtherOrder (D.member Z ν ξ t d))
      (O : NormalizedData P.pairCoordinates (splitLevi P (F.H (y t))))
      (J' : NormalizedData (splitLevi P (F.H (y t))) (L₀))
      (χ : PairCharacter O.parabolicData.parabolicPair),
      IsFlag P (rationalStabilizerRestriction P.adjoint (F.H (y t))) (F.H (y t)) O ∧
      χ.value.val = 1 ∧
      (∀ X, χ.differential X = k * κ (F.H (y t)) X.val) ∧
      J'.parabolicData.parabolic = L.data.parabolicData.parabolic.comap
        (SRV.elementCentralizer (F.H (y t))).incl ∧
      Function.Surjective J'.parabolicData.compact.coordinate ∧
      ∀ X : Representations.{0} (L₀), O.StagedEvaluation J' P.preservesBracket
        pr.preservesBracket χ (zeroTwist J') X L.data L.χ := by
  exact T.collected Z hf hs K hr (rationalStabilizerRestriction_surjective _ _)
    t d hd ho (F.fixes_centre (z₀) _ (fun p q ↦ (face_fixed P₀ t a d p q).mp))

#print axioms ordered_blocks
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
