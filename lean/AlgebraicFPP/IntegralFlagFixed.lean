import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagActive
import ClassicalFPP.SectionSixCentralIntegral
import AlgebraicFPP.SpinCompactStationary

/-! The Mellin transform of the point mass at the identity.
This gives an integral representation of a constant family of linear maps. -/

noncomputable section
open Module MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 470000

namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]


/-- Constant compact action has an integral with support at the identity.
The dependence on the moving character is therefore trivial. -/
def CentralIntegral.static (R : IntegralDatum) (I : Finset (Fin R.f))
    (B : Ray → M →ₗ[ℂ] N) (L : M →ₗ[ℂ] N) (hL : ∀ t, B t = L) :
    R.CentralIntegral I B where
  Ω := Unit
  measurable := inferInstance
  measure := Measure.dirac ()
  logarithm := fun _ ↦ 0
  internal := fun _ ↦ Submodule.zero_mem _
  ζ := 0
  parameter := 0
  family := fun _ _ ↦ L
  value := hL
  kernel := fun φ _ m _ ↦ φ (L m)
  integral := by intro φ v s hs m; simp
  meromorphic := fun _ _ _ _ _ ↦ analyticAt_const.meromorphicAt
  regular := fun _ _ _ ↦ continuousAt_const

local notation "J" => R.movingBlocks I
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "par" => SignedOrder.line R.exponents (J)
variable {a b : Grade R.blockNumber} {T : Operators (SignedOrder.line R.exponents (R.movingBlocks I))}

theorem constant_at_cut (ht : ConstantCrossings T)
    (ha : Refines a R.exponents (J))
    (hb : Respects (fun p q ↦ w (SignedOrder.slope (J)) p = w (SignedOrder.slope (J)) q) a b)
    (p : T.W a →ₗ[ℂ] T.W a) :
    Nonempty (R.CentralIntegral I (fun t ↦ (T.operator t a b (ha.forward t.val t.property b)).comp p)) := by
  obtain ⟨L⟩ := ht a b (fun t ↦ ha.forward t.val t.property b)
    (fun i j hp v u ↦ fixed_crossed_parameters hb _ v u i j hp)
  refine ⟨CentralIntegral.static R I _ ((T.operator origin a b (ha.forward _ origin.property _)).comp p) ?_⟩
  intro t
  exact congrArg (fun f : T.W a →ₗ[ℂ] T.W b ↦ f.comp p) ((L.centralIntegral hb).constant t)

#print axioms constant_at_cut
end ClassicalFPP.SectionSix.IntegralDatum
