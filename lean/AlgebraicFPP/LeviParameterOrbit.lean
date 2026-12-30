import SharedGK.Modules.Basic
import AlgebraicFPP.LeviParameterReflection
import ClassicalFPP.ParabolicLeviDerivedCharacter
import ClassicalFPP.CompactDerivedCoroot

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open Langlands.RootData
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerivedCartan_isCartan leviDerived_isKilling
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "D" => Q.leviDerived
local notation "hD" => Q.leviDerivedCartan
local notation "C₀" => Q.leviDerivedPositiveCartan
local notation "pr" => Q.leviDerivedCartanProjection
local notation "inc" => Q.leviDerivedCartanInclusion

local notation "S" => Q.leviDerivedPositiveCartan.rootSystem
local notation "R" => Q.C.rootSystem
local notation "V" => Module.Dual ℂ Q.C.h

open private CompactWeightData.exists_lift_with_invariant from ClassicalFPP.CompactDerivedCoroot

/-- An invariant condition on the shifted parameter holds for every
representative of the same Levi infinitesimal character. The value on
the full center is retained throughout. -/
theorem shifted_parameter_invariant [Q.ambientPair.Presentation]
    (Z : Representations.{u} Q.leviPair) [Nontrivial Z.V]
    {ξ η : V}
    (hξ : Q.HasLeviInfinitesimalCharacter Z (ξ - Q.rhoU))
    (hη : Q.HasLeviInfinitesimalCharacter Z (η - Q.rhoU))
    (W : (V) → Prop)
    (hstep : ∀ (α : Q.C.h.root), α.1 Q.grading = 0 →
      ∀ x, W x → W ((R).reflection α x)) (hW : W η) : W ξ := by
  obtain ⟨v,hv⟩ := exists_ne (0 : Z.V)
  obtain ⟨a,b⟩ := Q.hasLeviInfinitesimalCharacter_restrictions Z _ hξ
  obtain ⟨a',b'⟩ := Q.hasLeviInfinitesimalCharacter_restrictions Z _ hη
  let r (x : V) := (x - Q.rhoU).comp (inc).toLinearMap
  let c (x : V) := x.comp Q.leviCenterCartanInclusion
  have hχ : (C₀).centralCharacter (r ξ) = (C₀).centralCharacter (r η) := by
    apply AlgHom.ext
    intro z
    exact smul_left_injective ℂ hv ((a z v).symm.trans (a' z v))
  have hc : c ξ = c η := by
    apply LinearMap.ext
    intro z
    have he := smul_left_injective ℂ hv ((b z v).symm.trans (b' z v))
    exact sub_left_inj.mp he
  obtain ⟨w,hw⟩ := ((C₀).centralCharacter_eq_iff _ _).mp hχ
  let f (x : {x // W x}) := r x.val
  let l (x : {x // W x}) := c x.val
  have hs (β : Q.leviDerivedCartan.root) (x : {x // W x}) :
      ∃ y, f y = (S).reflection β (f x) ∧ l y = l x := by
    let α := Q.leviDerivedRootEquiv β
    exact ⟨⟨(R).reflection α.val x.val, hstep α.val α.property x.val x.property⟩,
      Q.shifted_levi_reflection β x.val⟩
  obtain ⟨y,hy,hz⟩ := CompactWeightData.exists_lift_with_invariant (S) f l
    (by intro β x; rw [RootPairing.Equiv.reflection_smul]; exact hs β x) w ⟨η,hW⟩
  have hd : y.val.comp (inc).toLinearMap = ξ.comp (inc).toLinearMap := by
    have h : r y.val = r ξ := hy.trans hw.symm
    unfold r at h
    rwa [LinearMap.sub_comp,LinearMap.sub_comp,sub_left_inj] at h
  have he : y.val = ξ := by
    have h : c y.val = c ξ := hz.trans hc.symm
    unfold c at h
    exact (Q.leviParameter_split y.val).symm.trans
      (by rw [hd,h]; exact Q.leviParameter_split ξ)
  exact he ▸ y.property

end ClassicalFPP.ProperThetaStableParabolic
