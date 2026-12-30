import AlgebraicFPP.ChamberConjugacy

/-! Action of a Lie automorphism on the characters in a fixed chamber. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PositiveCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)


namespace Normalizer
variable (f : g ≃ₗ⁅ℂ⁆ g) (hf : C.h.map f.toLieHom = C.h)

local notation "a" => f.ofSubalgebras C.h C.h hf

/-- The equality of characters expected under pullback by f. -/
def CharacterIdentity (f : g ≃ₗ⁅ℂ⁆ g) (hf : C.h.map f.toLieHom = C.h) : Prop :=
  ∀ x : Module.Dual ℂ C.h,
    (C.centralCharacter x).comp (envelopingCenterMapOfLieEquiv f) =
      C.centralCharacter (x.comp (f.ofSubalgebras C.h C.h hf).toLinearEquiv.toLinearMap)

theorem permutes_roots :
    ∃ E : C.h.root ≃ C.h.root, ∀ α : C.h.root, ∀ H : C.h, (E α).val ((a) H) = α.val H := by
  obtain ⟨E,_,hsp,_⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv C.h C.h f hf
  refine ⟨E.indexEquiv,fun α H ↦ ?_⟩
  obtain ⟨X,hX,hne⟩ := α.val.exists_ne_zero
  have hx : f X ≠ 0 := fun he ↦ hne (f.injective (he.trans f.map_zero.symm))
  have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
  have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace ((hsp α X).mpr hX) ((a) H)
  apply smul_left_injective ℂ hx
  exact h₂.symm.trans (((f.map_lie _ _).symm.trans (congrArg f h₁)).trans (f.map_smul _ _))

theorem of_positive
    (hp : ∀ β : C.h.root, 0 < (β.val ((a) C.positiveElement)).re ↔
      0 < (β.val C.positiveElement).re) :
    CharacterIdentity C f hf := by
  have hn (X : positiveRootSubalgebra C.h C.positiveElement) :
      f X.val ∈ positiveRootSubalgebra C.h C.positiveElement := by
    have h := positiveRootSubalgebra_comap_of_complex_lieEquiv f C.h C.h hf C.positiveElement
    rw [(positiveRootSubalgebra_eq_iff_root_signs _ _ _).mpr hp] at h
    exact (congrArg (fun T : LieSubalgebra ℂ g ↦ X.val ∈ T) h).mp X.property
  have hρ (H : C.h) : C.rho ((a) H) = C.rho H := by
    obtain ⟨E,he⟩ := permutes_roots C f hf
    simp only [PositiveCartan.rho,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,
      Finset.sum_filter]
    congr 1
    symm
    apply Fintype.sum_equiv E
    intro α
    have hb := hp (E α)
    rw [he] at hb
    by_cases h : 0 < (α.val C.positiveElement).re
    · rw [if_pos h,if_pos (hb.mp h)]
      exact (he α H).symm
    rw [if_neg h,if_neg (mt hb.mpr h)]
    rfl
  intro x
  refine centralCharacter_comp_centerMap_of_shiftedWeight C C f (a) (fun _ ↦ rfl) hn _ x ?_
  intro H
  rw [LinearMap.add_apply,hρ,LinearMap.add_apply]
  rfl

/-- A single root reflection does not change the central character. -/
theorem reflected (α : C.h.root) (e : C.h ≃ₗ⁅ℂ⁆ C.h)
    (hr : ∀ H : C.h, e H = H - α.val H • IsKilling.coroot α.val)
    (x : Module.Dual ℂ C.h) :
    C.centralCharacter (x.comp e.toLinearEquiv.toLinearMap) = C.centralCharacter x := by
  apply (C.centralCharacter_eq_iff _ _).mpr
  refine ⟨RootPairing.weylGroup.ofIdx C.rootSystem α,?_⟩
  change _ = C.rootSystem.reflection α x
  rw [C.rootSystem.reflection_apply]
  ext H
  change x (e H) = x H - x (IsKilling.coroot α.val) * α.val H
  rw [hr,map_sub,map_smul,smul_eq_mul,mul_comm]

end Normalizer
end ClassicalFPP.PositiveCartan
