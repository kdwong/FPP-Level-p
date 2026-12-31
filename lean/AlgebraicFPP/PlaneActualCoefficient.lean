import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualRows
import AlgebraicFPP.PlaneMixedFamily
import AlgebraicFPP.PlaneActualOrder

/-! The original discrete series and the standard integrals on the ray. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 710000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace MixedFrame
open SpinClifford
open OrdinaryGrading OrdinaryGrading.SplitMatrices
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
    {D : CompactWeightData P}
    {e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h}
    {o : PlaneSigns (rank α β) (zeroLength β) 0 1}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {R₁ : PairedLines (Fin (rank α β) × Bool) J₀} {Θ : Matrix J₀ J₀ ℂ}
    (M : MixedFrame C.fit e o R₁ Θ)
    {x : Fin (rank α β) → ℝ} {h : ℝ} {a : Grade (rank α β)}
    [pc : (splitLevi P (M.F.H a.val)).Presentation]
    (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin (rank α β) → ℂ) (rank α β))

variable (Z : Representations.{0} (splitLevi P (M.F.H a.val)))

variable [pL : (splitLevi P (M.F.H (face x a))).Presentation]

/-- The standard integrals for the given discrete coefficient.
In the stationary block we use the commuting algebra theorem at zero. -/
def Integrals (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ
    (rationalStabilizerCoordinate P.adjoint (M.F.H a.val)))
    (U₀ : CommonInner M.F (rationalStabilizerRestriction P.adjoint (M.F.H (face x a)))
      (2*M.n⁻¹) G (parameter 2 x) (parameter 2 (slope (moving C.degree x h)))
       (splitLevi P (M.F.H (face x a))) a x (moving C.degree x h)) : Prop :=
  ∃ L : AlgebraicKnappSteinFamily (G.member Z (parameter 2 x) (parameter 2 (slope (moving C.degree x h)))),
  M.F.OnCoroots 2 (SignedOrder.line x (moving C.degree x h)) L (G.eval Z (parameter 2 x) (parameter 2 (slope (moving C.degree x h)))) ∧
  RestrictionAtWalls (R := R₁) (θ := Complex.I) (n := M.n) (l := C.degree)
    (x := x) (h := h) (Z := Z) (fun i ↦ (1/2:ℂ) • rot i) G L ∧
  ∃ (fin : FiniteDimensional ℂ
      ((U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z ⟶
       (U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z))
    (split : ∀ {V : Representations.{0} (splitLevi P (M.F.H (face x a)))}
      (f : V ⟶ (U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z),
      Function.Injective (linearMap f) →
      ∃ p : (U₀.I.parameterFunctor (Orientation.zeroTwist U₀.I) pL.preservesBracket).obj Z ⟶ V, f ≫ p = 𝟙 V),
    U₀.OrderedIntegrals Z fin split D L

/-- Data at the origin. The linear blocks concern the full linear groups before
passing to their orientation subgroups. No assertion about a moving image is made. -/
def AtOrigin (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ
    (rationalStabilizerCoordinate P.adjoint (M.F.H a.val))) (μ τ : CompactType A) (j : Fin (rank α β)) (Y : HC.{0} ρ.pair) : Prop :=
  Z.IsIrreducible ∧
  (∀ (W : SRV.elementCentralizer (M.F.H a.val)) (v : Fin (rank α β) → ℝ),
      W.val = M.F.H v → Z.action W = 0) ∧
  RotatedRows C.degree (moving C.degree x h) j (fun i ↦ tangentFunctional (rationalStabilizerCoordinate P.adjoint (M.F.H a.val)) (rot i))
    (adjointAt K.complexPoints P.pairCoordinates) (typeAt K.complexPoints μ)
    (typeAt K.complexPoints τ) (M.F.direction a M.nz M.perp (moving C.degree x h))
    (planeSource (G.flag a) μ) Z.coaction ∧
  (∃ trial : Trial M.F R₁ τ.action C.degree j Complex.I, Fintype.card trial.I + 1 = 2*zeroLength β+2) ∧
  FullLinearBlocks (F := M.F) M.signs M.columns a Z C.degree x h ∧
  ∃ d, Dominant (SignedOrder.line x (moving C.degree x h) origin) d ∧
    IsSubquotient (ABPTV.inCoordinates ρ Y) (G.member Z (parameter 2 x) (parameter 2 (slope (moving C.degree x h))) origin d)

end MixedFrame
end ClassicalFPP.SectionSeven
