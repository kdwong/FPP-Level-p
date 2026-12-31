import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStationaryStage

/-! The normalization of the sorted comparison by evaluation at the identity. -/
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
variable {k : ℂ} {I : Finset (Fin r)}
    (T : CommonInner F v k D ν ξ Q a x I)
    (Z : Representations.{0} M)
local notation "J₀" => (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z

variable (hf : FiniteDimensional ℂ
      ((T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z ⟶
       (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z))
    (hs : ∀ {V : Representations.{0} Q}
      (f : V ⟶ (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z),
      Function.Injective (linearMap f) →
      ∃ p : (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z ⟶ V, f ≫ p = 𝟙 V)

local notation "N₀" => T.stage Z hf hs

/-- The evaluation normalization excludes arbitrary automorphisms
of the induced module in the comparison between orders. -/
def Normalized (t : Ray) (d : Grade r)
    (L : (N₀).OtherOrder (D.member Z ν ξ t d)) : Prop :=
  (N₀).eval.comp ((L.data.parameterEvaluation P.preservesBracket L.χ (N₀).Z).comp
    (linearMap L.e.hom)) = D.eval Z ν ξ t d

theorem sorted_normalized (t : Ray) (d : Grade r) (hd : Dominant (SignedOrder.line x I t) d)
    (ho : Sorts x I t d a) :
    ∃ L : (N₀).OtherOrder (D.member Z ν ξ t d),
      IsFlag (W := W) (L := Q) P v (F.H (face (SignedOrder.line x I t) d)) L.data ∧
      T.Normalized Z hf hs t d L ∧
      Nonempty (FlagRefinement (D.flag d) L.data T.I) ∧
      ∀ X, L.χ.differential X = k * κ (F.H (SignedOrder.line x I t)) X.val := by
  obtain ⟨N',R',ψ,hu,hF,hψ,hp,he⟩ := T.change t d hd ho
  refine ⟨FlagRefinement.sorted Z ν ξ T.R pQ.preservesBracket T.χ T.trivial T.agree hf hs
    R' hu t ψ hψ he,hF,?_,⟨R'⟩,hp⟩
  exact Classical.choose_spec (R'.induction P.preservesBracket pQ.preservesBracket Z
    (D.character ν ξ d t) ψ ((D.split d).compact_trivial (ν + (t.val : ℂ) • ξ)) hψ he)

#print axioms sorted_normalized
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
