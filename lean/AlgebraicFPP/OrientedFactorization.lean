import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedProductFormula
import AlgebraicFPP.OrientedFactorProduct
import AlgebraicFPP.OrientedCentralTransform

/-! The long product on a column multiplicity space. -/
noncomputable section
open Module Representation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionThree
local notation "Ray" => Set.Ici (0 : ℝ)
variable {R : IntegralDatum} {I : Finset (Fin R.f)} {K : Type} [Group K]
  {T V U W : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  (τ : Representation ℂ K T)
  {ρ : Representation ℂ K V} {η : Representation ℂ K U} {ω : Representation ℂ K W}

/-- In the compact realizations let the given long operator be the product of
the unchanged internal integral and a standard complementary intertwiner.
The matrix identity on the column multiplicities follows by postcomposition. -/
def OrderedColumnFactors.of_standard
    (B : Ray → ρ.IntertwiningMap η) (C : Ray → η.IntertwiningMap ω)
    {A : Ray → ρ.IntertwiningMap ω} (ha : ∀ t, A t = (C t).comp (B t))
    [FiniteDimensional ℂ (τ.IntertwiningMap ρ)]
    [FiniteDimensional ℂ (τ.IntertwiningMap η)]
    [FiniteDimensional ℂ (τ.IntertwiningMap ω)]
    (hb : R.CentralIntegral I (fun t ↦ IntertwiningMap.llcomp τ ρ η (B t)))
    (D : ∀ t, StandardIntertwinerFactorization.{0} (C t))
    (hf : ∀ t, letI := (D t).space_add; letI := (D t).space_module
      ∀ j, R.MovingFactors I α β τ t.val (IntertwiningMap.llcomp τ _ _ ((D t).factor j))) :
    R.OrderedColumnFactors I α β τ ρ ω A := by
  let a := (Module.finBasis ℂ (τ.IntertwiningMap ρ)).equivFun
  let b := (Module.finBasis ℂ (τ.IntertwiningMap η)).equivFun
  let c := (Module.finBasis ℂ (τ.IntertwiningMap ω)).equivFun
  refine ⟨_, _, _, fun _ ↦ a, fun _ ↦ c,
    fun t ↦ b.toLinearMap.comp ((IntertwiningMap.llcomp τ ρ η (B t)).comp a.symm.toLinearMap),
    fun t ↦ c.toLinearMap.comp ((IntertwiningMap.llcomp τ η ω (C t)).comp b.symm.toLinearMap),
    hb.transform a.symm.toLinearMap b.toLinearMap, ?_, ?_⟩
  · intro t
    exact MovingFactors.comp
      (MovingFactors.comp (MovingFactors.change b.symm) (MovingFactors.of_standard (D t) (hf t)))
      (MovingFactors.change c)
  · intro t
    rw [ha t, multiplicityMap_comp]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end ClassicalFPP.SectionSix.IntegralDatum
