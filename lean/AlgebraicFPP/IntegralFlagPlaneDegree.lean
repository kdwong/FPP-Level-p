import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialPlaneRegularity
import ClassicalFPP.SectionFourPlaneCompactHighestUniqueness

/-! The lowest possible compact degree in a three-axis restriction. -/
noncomputable section
open Module LieModule
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 690000
set_option maxRecDepth 2500
namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

theorem discrete_half_weight (k n j : ℕ) (v : planeDiscreteCarrier) (hv : v ≠ 0)
    (he : planeDiscreteH k v = ((n : ℂ)/2 - (j : ℂ)) • v) : ∃ l : ℕ, n = 2 * l := by
  obtain ⟨⟨s,r⟩,hr⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (Finsupp.ext h)
  have e := congrArg (fun x : planeDiscreteCarrier ↦ x (s,r)) he
  rw [planeDiscreteH_apply] at e
  have h : planeDiscreteWeight k s r = (n : ℂ) / 2 - j := mul_right_cancel₀ hr e
  cases s
  · change -((k : ℂ) + 2 * r) = _ at h
    have h' : 2 * (j : ℂ) = n + 2 * ((k : ℂ) + 2 * r) := by linear_combination 2*h
    have h'' : 2*j = n + 2*(k + 2*r) := by exact_mod_cast h'
    exact ⟨j - (k + 2*r),by omega⟩
  · change (k : ℂ) + 2 * r = _ at h
    have h' : (n : ℂ) = 2 * (j + ((k : ℂ) + 2 * r)) := by linear_combination -2*h
    exact ⟨j + (k + 2*r),by exact_mod_cast h'⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule compactLie W]
    [LieModule ℂ compactLie W] [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W]

theorem discrete_degree (k : ℕ)
    (φ : W →ₗ[ℂ] planeDiscreteCarrier) (hne : φ ≠ 0)
    (hφ : ∀ w : W, φ ⁅cartanH, w⁆ = (2 : ℂ) • planeDiscreteH k (φ w)) :
    ∃ l : ℕ, k ≤ l ∧ Module.finrank ℂ W = 2*l + 1 := by
  obtain ⟨n,⟨v,P⟩,_⟩ := TauCeti.existsUnique_nat_hasPrimitiveVectorWith (M := W) compact_sl2_spans
  have hn : Module.finrank ℂ W = n + 1 :=
    TauCeti.finrank_eq_of_hasPrimitiveVectorWith_of_eq_top compact_sl2_spans P
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  have hφ' : IsPlaneCartanEvaluation φ := by
    intro w
    change φ ⁅cartanH, w⁆ = (2 : ℂ) • (planeDiscreteLieAction k planeH) (φ w)
    rw [hφ,planeDiscreteLieAction_H]
  have hp : compact_sl2.HasPrimitiveVectorWith v (2 * ((n : ℂ) / 2)) := by
    rw [show 2 * ((n : ℂ) / 2) = n by ring]
    exact P
  let L := LieModule.toEnd ℂ compactLie W loweringF
  obtain ⟨j,hj⟩ : ∃ j : ℕ, φ ((L ^ j) v) ≠ 0 := by
    by_contra! h
    apply hne
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (n : ℂ) v P]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have e := planeEvaluation_lowering_eigenvector φ hφ' _ _ hp j
  change (planeDiscreteLieAction k planeH) (φ ((L ^ j) v)) = _ at e
  rw [planeDiscreteLieAction_H] at e
  obtain ⟨l,rfl⟩ := discrete_half_weight k n j _ hj e
  refine ⟨l,planeDiscreteEvaluation_degree_le k l v ?_ φ hne hφ,hn⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using P

#print axioms discrete_degree
end ClassicalFPP.SectionFour.RealPlane
