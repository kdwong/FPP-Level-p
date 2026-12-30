import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPlaneSpectrum

/-! Passage from the angular spectrum on the dual space to the compact type. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSeven.Axes.EigenSpanning

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {T : End ℂ V} {S : End ℂ W} {P Q : ℂ → Prop}

theorem imp (h : EigenSpanning T P) (hPQ : ∀ z, P z → Q z) :
    EigenSpanning T Q :=
  fun l hl ↦ h l (fun x z hx hp ↦ hl x z hx (hPQ z hp))

theorem image (h : EigenSpanning T P) (f : V →ₗ[ℂ] W)
    (hf : Function.Surjective f) (he : ∀ x, S (f x) = f (T x)) :
    EigenSpanning S P := by
  intro l hl
  have hz : l.comp f = 0 := h _ (fun x z hx hp ↦
    hl (f x) z (by rw [he,hx,map_smul]) hp)
  ext x
  obtain ⟨y,rfl⟩ := hf x
  exact LinearMap.congr_fun hz y

theorem basis (h : EigenSpanning T P) :
    ∃ (ι : Type) (b : Basis ι ℂ V), ∀ i, ∃ z, T (b i) = z • b i ∧ P z := by
  let A : Set V := {v | ∃ z, T v = z • v ∧ P z}
  have hs : Submodule.span ℂ A = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine eq_bot_iff.mpr fun f hf ↦ ?_
    change f = 0
    apply h
    intro x z hx hp
    exact (Submodule.mem_dualAnnihilator f).mp hf x
      (Submodule.subset_span (show x ∈ A from ⟨z,hx,hp⟩))
  obtain ⟨B,hB,hsp,hi⟩ := exists_linearIndependent ℂ A
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : B → V)) := by
    rw [Subtype.range_coe,hsp,hs]
  refine ⟨B,Basis.mk hi ht,fun i ↦ ?_⟩
  rw [Basis.mk_apply]
  exact hB i.property

theorem dual [FiniteDimensional ℂ V] (h : EigenSpanning T P) :
    EigenSpanning T.dualMap P := by
  obtain ⟨ι,b,hb⟩ := h.basis
  let _ := FiniteDimensional.fintypeBasisIndex b
  intro l hl
  apply b.dualBasis.ext
  intro i
  obtain ⟨z,hi,hz⟩ := hb i
  change l (b.dualBasis i) = 0
  refine hl _ z ?_ hz
  apply b.ext
  intro j
  change b.dualBasis i (T (b j)) = z * b.dualBasis i (b j)
  by_cases hji : j = i
  · subst j
    rw [hi,map_smul,smul_eq_mul]
  · obtain ⟨w,hj,_⟩ := hb j
    rw [hj,map_smul,b.dualBasis_apply_self,if_neg hji,smul_zero,mul_zero]

theorem primal [FiniteDimensional ℂ V] (h : EigenSpanning (-T.dualMap) P)
    (hp : ∀ z, P z → Q (-z)) : EigenSpanning T Q := by
  have h₁ : EigenSpanning T.dualMap Q := by
    intro l hl
    apply h
    intro x z hx hz
    refine hl x (-z) ?_ (hp z hz)
    exact (neg_neg (T.dualMap x)).symm.trans ((congrArg Neg.neg hx).trans
      (neg_smul z x).symm)
  apply h₁.dual.transport (Module.evalEquiv ℂ V).symm
  intro f
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ V).surjective f
  rw [LinearEquiv.symm_apply_apply]
  exact (LinearEquiv.symm_apply_apply (Module.evalEquiv ℂ V) (T v)).symm

/-- Restriction along an injective intertwiner, with the contragredient
spectrum on the larger space. -/
theorem restrict [FiniteDimensional ℂ V] (h : EigenSpanning (-S.dualMap) P)
    (i : V →ₗ[ℂ] W) (hi : Function.Injective i) (he : ∀ v, S (i v) = i (T v))
    (hp : ∀ z, P z → Q (-z)) : EigenSpanning T Q := by
  have h' : EigenSpanning (-T.dualMap) P := by
    apply h.image i.dualMap (LinearMap.dualMap_surjective_of_injective hi)
    intro φ
    apply LinearMap.ext
    intro v
    change -φ (i (T v)) = -φ (S (i v))
    rw [he]
  exact h'.primal hp

end ClassicalFPP.SectionSeven.Axes.EigenSpanning
