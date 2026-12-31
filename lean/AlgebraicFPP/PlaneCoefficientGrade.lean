import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneInitialGenuine
import AlgebraicFPP.PlaneOrientedMatrices
import AlgebraicFPP.PlaneMixedRay
import AlgebraicFPP.PlaneSimpleAtCollision
import AlgebraicFPP.PlaneSignedLift
import AlgebraicFPP.CompactTopology

/-! Central character and orientation of the fine inducing data on a prescribed grading. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace PlaneFlags
variable [MeasurableSpace K.K] [BorelSpace K.K]
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
    {D : CompactWeightData P}
    (e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
    (T : SpinTorus D e)



variable (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
local notation "B₁" => signedAxes e o
local notation "T₁" => T.reorient (axisFlips o)


variable [PreconnectedSpace K.K] {v : FullIndex s t 0 1 → ℝ}
    {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
    {a b : Grade (rank α β)}

local notation "I₀" => moving C.degree x h
local notation "par" => SignedOrder.line x (I₀)
open OrdinaryGrading OrdinaryGrading.SplitMatrices
variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {F₀ : SplitMatrices P (rank α β) J₀}
    [pc : (splitLevi P (F₀.H a.val)).Presentation]
    [pL : (splitLevi P (F₀.H (face x a))).Presentation]
    (Z : Representations.{0} (splitLevi P (F₀.H a.val)))
    (G : PlaneFlags P (splitLevi P (F₀.H a.val)) (Fin (rank α β) → ℂ) (rank α β))

local notation "B" => rationalStabilizerCoordinate P.adjoint (F₀.H a.val)
local notation "ν" => parameter 2 x
local notation "ξ" => parameter 2 (slope (I₀))
local notation "mod₀" => G.member Z ν ξ
local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ

open SpinClifford
local notation "pp" => (G.flag a).parabolicData


include K in
theorem negative_on_coefficient
    (hk : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis e.dualBasis)))
    (hZ : Z.IsIrreducible)
    (hG : IsFlag P (rationalStabilizerRestriction P.adjoint (F₀.H a.val))
      (F₀.H a.val) (G.flag a))
    (Y : HC.{0} ρ.pair) (hy : Simple Y) (ho : μ.Occurs (obj Y).coaction)
    (hs : ∃ d, Dominant (par origin) d ∧ IsSubquotient (obj Y) ((mod₀) origin d))
    (j₀ : Fin (rank α β)) :
    ∃ c : B →ₐ[ℂ] ℂ, c.comp (pp).compact.coordinate.toAlgHom = (T₁).z ∧
      ∀ y, atPoint c Z.coaction y = -y := by
  obtain ⟨c,hc,hc',ha⟩ := central_point_at_stabilizer (P := P) hk (F₀.H a.val) T.z hz
  have he : c.comp (pp).compact.coordinate.toAlgHom = T.z := by rw [hG.compact]; exact hc
  obtain ⟨d,_,h⟩ := hs
  refine ⟨c,he,G.negative Z ν ξ a origin (G.occurs Z ν ξ K d a origin origin (obj Y) h ho)
    hZ c hc' ha ?_⟩
  rw [he]
  exact initial_genuine C e T o hk hz hμ Y ((ABPTV.inCoordinates_simple ρ Y).mp hy) ho j₀

variable {R₁ : PairedLines (Fin (rank α β) × Bool) J₀} {Θ : Matrix J₀ J₀ ℂ}
    (W₀ : OrthogonalPlanes F₀ R₁ Θ)
local notation "Y₁" => fun i ↦ D.h.incl (pairedPlane C.fit (B₁) i)

include W₀ in
theorem oriented_at_grade
    (hreal : ∀ X i j, F₀.L (complexificationConjugation g X) i j = conj (F₀.L X i j))
    (hy : ∀ i, F₀.L ((Y₁) i).val = Complex.I • R₁.circle i)
    (hG : IsFlag P (rationalStabilizerRestriction P.adjoint (F₀.H a.val))
      (F₀.H a.val) (G.flag a))
    (hzero : ∀ (Y : SRV.elementCentralizer (F₀.H a.val)) (v : Fin (rank α β) → ℝ),
      Y.val = F₀.H v → Z.action Y = 0) :
    ∃ H : PositiveCartan (ℂ ⊗[ℝ] g), P.StableCartan H ∧ F₀.H a.val ∈ H.h ∧ H.h ≤ (pp).parabolic ∧
      positiveRootSubalgebra H.h H.positiveElement ≤ (pp).parabolic ∧
      ∃ k : Fin (rank α β) → H.h, (∀ i, (k i).val = (2:ℂ) • ((Y₁) i).val) ∧
        PlaneRotation.Oriented H (pp).parabolic (Z.action.comp (pp).projection) k := by
  apply W₀.oriented a (Y₁) hreal hy _ hG.parabolic
  intro X hX
  exact hzero ((pp).projection X) a.val
    ((hG.fixed X (by rw [hX]; exact lie_self _)).trans hX)

omit ρ pc in
include W₀ in
theorem rotations_at_grade (hy : ∀ i, F₀.L ((Y₁) i).val = Complex.I • R₁.circle i) :
    ∃ rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ B, ∀ i,
      ((splitLevi P (F₀.H a.val)).inclusion (rot i)).val = (2:ℂ) • ((Y₁) i).val := by
  obtain ⟨q,hq⟩ := W₀.exists_circles a.val Complex.I
  refine ⟨fun i ↦ (2:ℂ) • q i,fun i ↦ ?_⟩
  rw [map_smul]
  exact congrArg ((2:ℂ) • ·) (F₀.faithful ((hq i).trans (hy i).symm))

#print axioms negative_on_coefficient
#print axioms oriented_at_grade
#print axioms rotations_at_grade
end PlaneFlags
end ClassicalFPP.SectionSeven
