import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStandardFactors

/-! Restriction of the ordinary integral hypotheses to the deformation of Lemma 7.4. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000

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

theorem integrals_of_factors (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ
    (rationalStabilizerCoordinate P.adjoint (M.F.H a.val)))
    (U₀ : CommonInner M.F (rationalStabilizerRestriction P.adjoint (M.F.H (face x a)))
      (2*M.n⁻¹) G (parameter 2 x) (parameter 2 (slope (moving C.degree x h)))
       (splitLevi P (M.F.H (face x a))) a x (moving C.degree x h))
    (hS : M.StandardFactors G Z rot) :
    Integrals C M G Z rot U₀ := by
  let L := Classical.choose hS
  have ha := (Classical.choose_spec hS).1
  have hu := (Classical.choose_spec hS).2 x h C.degree U₀
  let H := Classical.choose hu
  let B := G.onLine Z (parameter 2 x) (parameter 2 (slope (moving C.degree x h))) L.family
  have hr := ClosedIntegrals.planes (D := G) (Z := Z) L x (moving C.degree x h)
  have hw := ClosedIntegrals.walls (G₁ := G) (l := C.degree) (x := x) (h := h)
    (Z := Z) (R := R₁) (θ := Complex.I) (n := M.n) (fun i ↦ (1/2:ℂ) • rot i) L ha
  have hf := CommonInner.NormalizedStages.to_ordered U₀ Z H.finite H.split D B
    (Classical.choose_spec hu)
  exact ⟨B,hr,hw,H.finite,H.split,hf⟩

#print axioms integrals_of_factors
end MixedFrame
end ClassicalFPP.SectionSeven
