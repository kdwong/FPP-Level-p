import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryNormalizedData

/-! The trace entering normalized induction is unchanged on removing
a central summand. We work with the actual inverse image of the
radical, so no choice of a complement enters the assertion. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 360000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
variable {A B g l t : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [LieRing t] [LieAlgebra ℂ t]
    {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [U : L.Presentation]
    (N : NormalizedData P L) (p : t →ₗ⁅ℂ⁆ g)

local notation "D" => N.parabolicData
local notation "I" => (D).radicalEmbedding

def inverseRadical : Submodule ℂ t :=
  (LinearMap.range (I)).comap p.toLinearMap

def projectRadical : N.inverseRadical p →ₗ[ℂ] (D).radical.V :=
  let E := LinearEquiv.ofInjective (I) (D).radical_injective
  E.symm.toLinearMap.comp ((p.toLinearMap.comp (N.inverseRadical p).subtype).codRestrict
    (LinearMap.range (I)) fun v ↦ v.property)

theorem projectRadical_eq (v : N.inverseRadical p) :
    (I) (N.projectRadical p v) = p v.val := by
  let E := LinearEquiv.ofInjective (I) (D).radical_injective
  let u : LinearMap.range (I) := ⟨p v.val, v.property⟩
  exact congrArg Subtype.val (E.apply_symm_apply u)

theorem projectRadical_surjective (hp : Function.Surjective p) :
    Function.Surjective (N.projectRadical p) := by
  intro w
  obtain ⟨v,hv⟩ := hp ((I) w)
  let u : N.inverseRadical p := ⟨v,w,hv.symm⟩
  exact ⟨u,(D).radical_injective ((N.projectRadical_eq p u).trans hv)⟩

def inverseRadicalAction (x : t) (X : (D).parabolic) (hx : p x = X.val) :
    Module.End ℂ (N.inverseRadical p) :=
  (ad ℂ t x).restrict (by
    intro v hv
    obtain ⟨w,hw⟩ := hv
    refine ⟨(D).radical.action X w,?_⟩
    change (I) _ = p ⁅x,v⁆
    rw [LieHom.map_lie,hx,(D).radical_action,hw]
    rfl)

theorem halfTrace_inverseRadical [FiniteDimensional ℂ t] (hp : Function.Surjective p)
    (hc : ∀ x y : t, p y = 0 → ⁅x,y⁆ = 0)
    (x : t) (X : (D).parabolic) (hx : p x = X.val) :
    (1/2 : ℂ) * LinearMap.trace ℂ (N.inverseRadical p) (N.inverseRadicalAction p x X hx) =
      N.halfDensity.differential X := by
  let q := N.projectRadical p
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (N.projectRadical_surjective p hp))
  have hs' (w : (D).radical.V) : q (s w) = w := LinearMap.congr_fun hs w
  let A₀ := N.inverseRadicalAction p x X hx
  have hq (v : N.inverseRadical p) : p v.val = (I) (q v) := (N.projectRadical_eq p v).symm
  have hA : (A₀.comp s).comp q = A₀ := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ⁅x,(s (q v)).val⁆ = ⁅x,v.val⁆
    apply sub_eq_zero.mp
    rw [← lie_sub]
    exact hc _ _ (by rw [map_sub,hq,hq,hs',sub_self])
  have hB : q.comp (A₀.comp s) = (D).radical.action X := by
    apply LinearMap.ext
    intro w
    apply (D).radical_injective
    change (I) (q (A₀ (s w))) = (I) ((D).radical.action X w)
    rw [← hq,(D).radical_action]
    change p ⁅x,(s w).val⁆ = _
    rw [LieHom.map_lie,hx,hq,hs']
  rw [N.halfTrace,← hB,LinearMap.trace_comp_comm' (A₀.comp s) q,hA]

#print axioms halfTrace_inverseRadical
end ClassicalFPP.OrdinaryInduction.NormalizedData
