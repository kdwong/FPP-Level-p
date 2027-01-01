import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneNonzero
import AlgebraicFPP.IntegralFlagColumnImage

/-! The degree of a local three-axis constituent seen in a column. -/
noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1280000
set_option maxRecDepth 3000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance degreeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance degreeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)


namespace SignedDiscrete

variable {m k : ℕ} {hk : 2 ≤ k}
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]


include hτ in
theorem rotation (F : τ.IntertwiningMap (compact m k hk)) (hf : F ≠ 0)
    (t : ℝ) :
    ∃ l : ℕ, Module.finrank ℂ U = 2*l + 1 ∧ ∃ v : U, v ≠ 0 ∧
      τ (planeCircleRotation t) v = ((Real.cos t : ℂ) + Complex.I * Real.sin t) ^ l • v := by
  obtain ⟨l,_,he⟩ := degree τ hτ F hf
  obtain ⟨e,ht⟩ := planeVk_equiv_of_finrank τ hτ l he
  let w := (planeVkWitness l).highest
  refine ⟨l,he,e.symm w,fun hz ↦ (planeVkWitness l).highest_ne_zero
    ((e.apply_symm_apply _).symm.trans ((congrArg e hz).trans (map_zero e))),?_⟩
  apply e.injective
  rw [ht,map_smul,e.apply_symm_apply]
  exact planeVk_circle _ _

end SignedDiscrete
end ClassicalFPP.SectionFour.RealPlane

namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionFour.RealPlane
variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ planeCompactGroup V}

theorem degree_le (F : CircleFrame (R := R) α ρ) (a : Fin R.r)
    (h : InColumns (R := R) α ρ τ)
    (p : U →ₗ[ℂ] V) (ho : F.OtherWeights p τ (Finset.univ.erase a))
    (t : ℝ) (ht : F.unit = (Real.cos t : ℂ) + Complex.I * Real.sin t)
    (hs : ∀ x, p (τ (F.circle none) x) = σ (planeCircleRotation t) (p x))
    {l : ℕ} {v : V} (hv : v ∈ LinearMap.range p) (hn : v ≠ 0)
    (he : σ (planeCircleRotation t) v = ((Real.cos t : ℂ) + Complex.I * Real.sin t) ^ l • v) :
    l ≤ R.l a + 1 := by
  obtain ⟨M⟩ := F.monomial_of_image p h ho hv hn (t := l)
    (fun u hu ↦ by rw [hs,hu,he,ht,zpow_natCast])
  exact M.plane a

#print axioms degree_le
end ClassicalFPP.SectionSix.IntegralDatum
