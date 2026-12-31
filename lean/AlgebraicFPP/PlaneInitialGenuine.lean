import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNegativeFibre
import AlgebraicFPP.PlaneCentralStabilizer
import AlgebraicFPP.SpinWeightDichotomy
import AlgebraicFPP.PlaneOrientedLowest
import AlgebraicFPP.CompactTopology

/-! Genuineness on the plane coefficient follows from the bottom spin weight. -/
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
    {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
    {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
    (D₀ : BottomLayerCartan D Q)
    (e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
    (T : SpinTorus D e)



variable (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
local notation "B₁" => signedAxes e o
local notation "T₁" => T.reorient (axisFlips o)


variable [PreconnectedSpace K.K] {v : FullIndex s t 0 1 → ℝ}
    {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
    {a b : Grade (rank α β)}


theorem initial_genuine (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis e.dualBasis)))
    (Y : HC.{0} ρ.pair) (hi : (ABPTV.inCoordinates ρ Y).IsIrreducible)
    (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction) (j : Fin (rank α β)) :
    ∀ w, atPoint T.z μ.action w = -w := by
  rw [←signedAxes_dual] at hμ
  rcases (T₁).integral_or_genuine hc (fun _ ↦ hz) hi ho hμ with ⟨m,hm⟩|hgen
  · let i : Fin (rank α β) ⊕ Fin (zeroLength β) := Sum.inr (Fin.castLE C.fit j)
    have hq := spin_rows_repr (B₁).dualBasis (tailWeight α C.size) 0 i
    rw [Basis.dualBasis_repr] at hq
    have hm' := hm i
    change C.initial (B₁).dualBasis ((B₁) i) = _ at hm'
    have eq : (m i : ℂ) = 0 + 1/2 := hm'.symm.trans (hq.trans (by simp [i]))
    have eq' : (2:ℂ) * m i = 1 := by rw [eq]; norm_num
    have eq₁ : 2 * m i = 1 := by exact_mod_cast eq'
    omega
  exact (T₁).genuine_type hgen ho

#print axioms initial_genuine
end PlaneFlags
end ClassicalFPP.SectionSeven
