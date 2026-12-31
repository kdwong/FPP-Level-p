import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParabolicFactors
import AlgebraicFPP.PlaneRelativeGrading
import AlgebraicFPP.PlaneLinearSummand
import AlgebraicFPP.PlaneCollectedOrder

/-! The Lie algebra of the intermediate induction on a genuine exceptional ray. -/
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


variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  {D : PlaneFlags P M U r} {ν ξ : Dual ℂ U}


open Representations SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

namespace CommonInner

variable {k : ℂ} [pL : (splitLevi P (F.H (face x a))).Presentation]
    (T : CommonInner F (rationalStabilizerRestriction P.adjoint (F.H (face x a))) k
      D ν ξ (splitLevi P (F.H (face x a))) a x (moving l x h))
    (Z : Representations.{0} M)


variable (hf : FiniteDimensional ℂ
      ((T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z ⟶
       (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z))
    (hs : ∀ {V : Representations.{0} (splitLevi P (F.H (face x a)))}
      (f : V ⟶ (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z),
      Function.Injective (linearMap f) →
      ∃ p : (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z ⟶ V, f ≫ p = 𝟙 V)


variable (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal)


variable (P₀ : Planes m l x h)


variable (t : Ray) (d : Grade r)
    [pr : (splitLevi P (F.H (SignedOrder.line x (moving l x h) t))).Presentation]


variable {T Z hf hs t d}
namespace Collected


variable (Y : T.Collected Z hf hs t d)


include Y in
theorem sublevi : SRV.elementCentralizer (F.H (face x a)) ≤
    SRV.elementCentralizer (F.H (SignedOrder.line x (moving l x h) t)) := by
  rw [Y.flag.centralizer]
  exact (F.axes _).centralizer_le (F.axes _) F.faithful (by
    intro i j he
    rcases (face_eq ((SignedOrder.line x (moving l x h) t)) d i j).mp he with rfl|⟨hi,hj⟩
    · rfl
    exact hi.trans hj.symm)

open OrthogonalPlanes PairedLines
variable {R : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
    (W' : OrthogonalPlanes F R Θ) (S : Signed R Θ 1)
    {n : ℕ} (c : Fin n ↪ Fin r) (hc : ∀ i, i ∈ Set.range c ↔ 0 < (SignedOrder.line x (moving l x h) t) i)

local notation "R₀" => W'.linearSummand S c (line_nonneg P₀ t) hc
local notation "D₀" => relativeGrade (y := (SignedOrder.line x (moving l x h) t)) c d

theorem relative_graded :
    Graded Y.J' ((R₀).embed (D₀)) (LieSubalgebra.inclusion Y.sublevi) :=
  Y.flag.relative Y.outer Y.R Y.inner _ (W'.summand_face S c (line_nonneg P₀ t) hc d) Y.sublevi

variable {A' B' m' : Type} [CommRing A'] [HopfAlgebra ℂ A']
  [CommRing B'] [HopfAlgebra ℂ B'] [LieRing m'] [LieAlgebra ℂ m']
  {P' : GKCoordinates A' (SRV.elementCentralizer (planeDiagonal (SignedOrder.line x (moving l x h) t ∘ c)))}
  [P'.Presentation] {M' : GKCoordinates B' m'} [M'.Presentation]
  {N : NormalizedData P' M'}
  {j : m' →ₗ⁅ℂ⁆ SRV.elementCentralizer (planeDiagonal (SignedOrder.line x (moving l x h) t ∘ c))}

theorem relative_block (hN : Graded N (D₀) j) :
    ∃ U : ParityTensor.BlockProjection N Y.J' (l := (R₀).fst.ker),
      Function.Bijective U.factors ∧
      (∀ z : Y.J'.parabolicData.parabolic, (R₀).split z.val = ((U.lin z).val,U.res z)) ∧
      (∀ z, Y.J'.halfDensity.differential z = N.halfDensity.differential (U.lin z)) := by
  have hY := Y.relative_graded P₀ W' S c hc
  let D₁ := (R₀).blockProjection hN hY
  exact ⟨D₁,⟨D₁.faithful,(R₀).both_onto hN hY⟩,(R₀).on_parabolic hN hY,D₁.density⟩

#print axioms relative_block
end Collected
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
