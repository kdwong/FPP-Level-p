import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagComplementary
import AlgebraicFPP.IntegralFlagFixed
import AlgebraicFPP.OrientedFactorization

/-! The factorization on a compact multiplicity space through the stationary cut. -/
noncomputable section
open Representation Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 460000
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder


variable {R : IntegralDatum} {I : Finset (Fin R.f)}

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

local notation "J" => R.movingBlocks I

local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber


variable {K E : Type} [Group K] [AddCommGroup E] [Module ℂ E]
  (α : Representation ℂ K R.LargeSpace) (ρ : Representation ℂ K R.SmallSpace)
  (τ : Representation ℂ K E)
local notation "par" => SignedOrder.line R.exponents (J)


variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {γ : Representation ℂ K V} {ω : Representation ℂ K W} {α ρ τ}

theorem WallActions.ordered {T : Operators (par)}
    (hw : WallActions (I := I) α ρ τ T) (ht : ConstantCrossings T)
    {a : Grade R.blockNumber} (hs : Refines a R.exponents (J))
    (p : T.W a →ₗ[ℂ] T.W a) (op : Ray → γ.IntertwiningMap ω)
    (i : ∀ _ : Ray, τ.IntertwiningMap γ ≃ₗ[ℂ] T.W a)
    (j : ∀ _ : Ray, τ.IntertwiningMap ω ≃ₗ[ℂ] T.W (opposite a))
    (he : ∀ t, (j t).toLinearMap.comp (IntertwiningMap.llcomp τ γ ω (op t)) =
      (T.operator t a (opposite a) (hs.forward _ t.property _)).comp
        (p.comp (i t).toLinearMap)) :
    Nonempty (R.OrderedColumnFactors I α ρ τ γ ω op) := by
  obtain ⟨b,hb,ha⟩ := hs.cut
  let B (t : Ray) := (T.operator t a b (hs.forward _ t.property b)).comp p
  let C (t : Ray) := T.operator t b (opposite a) (ha.forward hs t.val t.property)
  obtain ⟨L⟩ := constant_at_cut ht hs hb p
  let u := (Module.finBasis ℂ (T.W a)).equivFun
  let v := (Module.finBasis ℂ (T.W b)).equivFun
  let z := (Module.finBasis ℂ (T.W (opposite a))).equivFun
  refine ⟨_,_,_,fun t ↦ (i t).trans u,fun t ↦ (j t).trans z,
    fun t ↦ v.toLinearMap.comp ((B t).comp u.symm.toLinearMap),
    fun t ↦ z.toLinearMap.comp ((C t).comp v.symm.toLinearMap),
    L.transform u.symm.toLinearMap v.toLinearMap,?_,?_⟩
  · intro t
    exact .comp (.comp (.change v.symm) (hw.complementary hs t b ha)) (.change z)
  · intro t
    have h := he t
    rw [T.cocycle _ _ b _ (hs.forward _ t.property b) (ha.forward hs _ t.property) (hs.forward _ t.property (opposite a))] at h
    apply LinearMap.ext
    intro f
    have hh := LinearMap.congr_fun h f
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at hh
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,B,C,hh]

#print axioms WallActions.ordered
end ClassicalFPP.SectionSix.IntegralDatum
