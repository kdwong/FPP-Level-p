import ClassicalFPP.PositiveCartanConjugateCharacter
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.RationalFirstLevel
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import TauCeti.LinearAlgebra.RootSystem.Positive

/-! Conjugacy of positive Cartans. An automorphism of the complex
Lie algebra carrying one positive system to the other and fixing
the centre of the enveloping algebra identifies the two simple
systems and their coroots. The regular elements may differ. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

namespace ClassicalFPP.PositiveCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C J : PositiveCartan g}

/-- An identification of two positive Cartans by an automorphism
acting trivially on the centre of the enveloping algebra. -/
structure ChamberConjugacy (C J : PositiveCartan g) where
  f : g ≃ₗ⁅ℂ⁆ g
  cartan : C.h.map f.toLieHom = J.h
  chamber : ∀ β : J.h.root,
    0 < (β.val (f.ofSubalgebras C.h J.h cartan C.positiveElement)).re ↔
    0 < (β.val J.positiveElement).re
  center : ∀ z : C.Center, envelopingCenterMapOfLieEquiv f z = z

namespace ChamberConjugacy

variable (c : ChamberConjugacy C J)

abbrev hEquiv : C.h ≃ₗ⁅ℂ⁆ J.h := c.f.ofSubalgebras C.h J.h c.cartan
abbrev dual : Module.Dual ℂ C.h ≃ₗ[ℂ] Module.Dual ℂ J.h :=
  c.hEquiv.symm.toLinearEquiv.dualMap

theorem dual_apply (x : Module.Dual ℂ C.h) (H : C.h) :
    c.dual x (c.hEquiv H) = x H :=
  congrArg x (c.hEquiv.symm_apply_apply H)

private theorem roots_exist :
    ∃ F : C.h.root ≃ J.h.root,
      (∀ α, J.rootSystem.root (F α) = c.dual (C.rootSystem.root α)) ∧
      ∀ α, J.rootSystem.coroot (F α) = c.hEquiv (C.rootSystem.coroot α) := by
  obtain ⟨E,hcor,hsp,_⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv
    C.h J.h c.f c.cartan
  refine ⟨E.indexEquiv, ?_, fun α ↦ Subtype.ext (hcor α)⟩
  intro α
  apply LinearMap.ext
  intro Y
  obtain ⟨H,rfl⟩ := c.hEquiv.surjective Y
  refine Eq.trans ?_ (c.dual_apply (C.rootSystem.root α) H).symm
  obtain ⟨X,hX,hne⟩ := α.val.exists_ne_zero
  have hx : c.f X ≠ 0 := fun he ↦ hne (c.f.injective (he.trans c.f.map_zero.symm))
  have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
  have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace ((hsp α X).mpr hX) (c.hEquiv H)
  apply smul_left_injective ℂ hx
  exact h₂.symm.trans (((c.f.map_lie _ _).symm.trans (congrArg c.f h₁)).trans (c.f.map_smul _ _))

def roots : C.h.root ≃ J.h.root := c.roots_exist.choose

theorem root (α : C.h.root) :
    J.rootSystem.root (c.roots α) = c.dual (C.rootSystem.root α) :=
  c.roots_exist.choose_spec.1 α

theorem coroot (α : C.h.root) :
    J.rootSystem.coroot (c.roots α) = c.hEquiv (C.rootSystem.coroot α) :=
  c.roots_exist.choose_spec.2 α

theorem root_eval (α : C.h.root) (H : C.h) : (c.roots α).val (c.hEquiv H) = α.val H := by
  change J.rootSystem.root (c.roots α) _ = C.rootSystem.root α _
  rw [c.root, dual_apply]

theorem positive (α : C.h.root) : J.rootBase.IsPos (c.roots α) ↔ C.rootBase.IsPos α := by
  rw [J.rootBase_isPos_iff, C.rootBase_isPos_iff, ← c.chamber]
  exact iff_of_eq (by rw [show c.f.ofSubalgebras C.h J.h c.cartan = c.hEquiv from rfl, c.root_eval])

/-- Simplicity is indecomposability in the positive system. -/
theorem simple (α : C.h.root) : c.roots α ∈ J.simpleRoots ↔ α ∈ C.simpleRoots := by
  unfold simpleRoots
  rw [TauCeti.mem_support_iff_isPos_and_forall_ne_add,
    TauCeti.mem_support_iff_isPos_and_forall_ne_add, c.positive]
  apply and_congr_right
  intro _
  constructor
  · intro h i j hi hj eq
    apply h (c.roots i) (c.roots j) ((c.positive i).mpr hi) ((c.positive j).mpr hj)
    rw [c.root, c.root, c.root, eq, map_add]
  · intro h i j hi hj eq
    obtain ⟨i,rfl⟩ := c.roots.surjective i
    obtain ⟨j,rfl⟩ := c.roots.surjective j
    apply h i j ((c.positive i).mp hi) ((c.positive j).mp hj)
    apply c.dual.injective
    rw [map_add, ← c.root, ← c.root, ← c.root]
    exact eq

theorem positive_subalgebra (X : positiveRootSubalgebra C.h C.positiveElement) :
    c.f X.val ∈ positiveRootSubalgebra J.h J.positiveElement := by
  have h := positiveRootSubalgebra_comap_of_complex_lieEquiv c.f C.h J.h c.cartan C.positiveElement
  rw [(positiveRootSubalgebra_eq_iff_root_signs _ _ _).mpr c.chamber] at h
  exact (congrArg (fun T : LieSubalgebra ℂ g ↦ X.val ∈ T) h).mp X.property

theorem rho (H : C.h) : J.rho (c.hEquiv H) = C.rho H := by
  simp only [PositiveCartan.rho, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply,
    Finset.sum_filter]
  congr 1
  symm
  apply Fintype.sum_equiv c.roots
  intro α
  have h := (C.rootBase_isPos_iff α).symm.trans
    ((c.positive α).symm.trans (J.rootBase_isPos_iff (c.roots α)))
  by_cases ha : 0 < (α.val C.positiveElement).re
  · rw [if_pos ha, if_pos (h.mp ha), c.root, c.dual_apply]
  · rw [if_neg ha, if_neg (mt h.mpr ha)]
    rfl

theorem centralCharacter (x : Module.Dual ℂ C.h) :
    J.centralCharacter (c.dual x) = C.centralCharacter x := by
  have h := centralCharacter_comp_centerMap_of_shiftedWeight C J c.f c.hEquiv
    (fun _ ↦ rfl) c.positive_subalgebra x (c.dual x)
    (fun H ↦ by rw [LinearMap.add_apply, c.dual_apply, c.rho, LinearMap.add_apply])
  apply AlgHom.ext
  intro z
  have hz := DFunLike.congr_fun h z
  rw [AlgHom.comp_apply,c.center] at hz
  exact hz

end ChamberConjugacy
end ClassicalFPP.PositiveCartan
