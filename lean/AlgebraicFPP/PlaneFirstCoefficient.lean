import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneHighestPolarization
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! Recovery of the compact highest coefficient from the first discrete plane coefficients. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


namespace PlaneFibre
variable (U : EvenRow l u) (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i)
    (ht : U.HasTorus H)
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ R]
    (hdim : finrank ℂ R * 2 ^ r = finrank ℂ X)
    (T : PlaneFibre l u F e θ δ b H c d)


include ht hl hθ hdim in
theorem first_coefficient [IsIrreducible δ] (hs : Function.Surjective (TensorProduct.lift b))
    (f : Dual ℂ M)
    (hf : ∀ i v, f (rowAction c (T.rotation i) v) = ((2*(l i:ℤ) : ℤ) : ℂ) * f v)
    (g : letI := c; letI := d; Hom ℂ B M L)
    (hg : letI := c; letI := d; g ≠ 0) :
    ∃ e₀ : Dual ℂ R, ∀ v, f v = e₀ (T.pr 1 0 (g v)) := by
  let _ := c
  let _ := d
  let p := LinearMap.toSpanSingleton ℂ (Hom ℂ B M L) g
  have hp : Function.Injective p := by
    intro a b hab
    have hn : g.toLinearMap ≠ 0 := fun e ↦ hg (Hom.ext (fun v ↦ LinearMap.congr_fun e v))
    exact smul_left_injective ℂ hn (show a • g.toLinearMap = b • g.toLinearMap from
      congrArg (fun k : Hom ℂ B M L ↦ k.toLinearMap) hab)
  let W := T.on_copies (Y := ℂ) U ht hs p hp
  have hi : W.restriction 1 ≠ 0 := fun he ↦ one_ne_zero (W.restriction_injective hθ hl hdim
    (he.trans W.restriction.map_zero.symm))
  let a := (W.restriction 1).toLinearMap
  have ha : Function.Injective a :=
    (IsIrreducible.injective_or_eq_zero (W.restriction 1)).resolve_right hi
  let e₀ := (f.comp ((b u).comp T.embed)).comp (LinearMap.leftInverse a)
  have he (y) : e₀ (T.pr 1 0 (g (b u (T.embed y)))) = f (b u (T.embed y)) := by
    have hEq : T.pr 1 0 (g (b u (T.embed y))) = a y := by
      change _ = T.pr 1 0 (((1:ℂ) • g) (b u (T.embed y)))
      rw [one_smul]
    rw [hEq]
    change f (b u (T.embed (LinearMap.leftInverse a (a y)))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr ha)]
  let q := e₀.comp ((T.pr 1 0).comp g.toLinearMap)
  have hq (i v) : q (rowAction c (T.rotation i) v) = ((2*(l i:ℤ):ℤ):ℂ) * q v := by
    change e₀ (T.pr 1 0 (g (rowAction c _ v))) = _
    rw [←rowAction_natural,T.weight,map_smul]
    simp [q,stringWeight]
  have hfq : f - q = 0 := by
    refine T.weight_unique U hθ hl ht hdim hs _ ?_ (fun y ↦ sub_eq_zero.mpr (he y).symm)
    intro i v
    rw [LinearMap.sub_apply,hf,hq,LinearMap.sub_apply,mul_sub]
  exact ⟨e₀,fun v ↦ LinearMap.congr_fun (sub_eq_zero.mp hfq) _⟩

#print axioms first_coefficient
end PlaneFibre
end ClassicalFPP.SectionSeven
