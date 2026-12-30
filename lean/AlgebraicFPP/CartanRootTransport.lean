import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Analysis.Complex.Basic

/-! Conjugating generalized root spaces and positive root subalgebras.
The Lie algebra need not be semisimple. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 530000

variable {L M : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]

/-- A Lie isomorphism and its restriction to the given Cartan subalgebras. -/
structure CartanTransport (D : LieSubalgebra ℂ L) (E : LieSubalgebra ℂ M) where
  F : L ≃ₗ⁅ℂ⁆ M
  e : D ≃ₗ⁅ℂ⁆ E
  eq : ∀ T, (e T).val = F T.val

namespace CartanTransport

variable {D : LieSubalgebra ℂ L} {E : LieSubalgebra ℂ M} (C : CartanTransport D E)

def symm : CartanTransport E D where
  F := C.F.symm
  e := C.e.symm
  eq T := by
    apply C.F.injective
    change C.F (C.e.symm T).val = C.F (C.F.symm T.val)
    rw [← C.eq,LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply]

/-- The contragredient action on weights. -/
def push (a : Module.Dual ℂ D) : Module.Dual ℂ E :=
  a.comp C.e.symm.toLinearEquiv.toLinearMap

@[simp] theorem push_apply (a : Module.Dual ℂ D) (x : E) :
    C.push a x = a (C.e.symm x) := rfl

@[simp] theorem push_symm (a : Module.Dual ℂ D) : C.symm.push (C.push a) = a := by
  ext x
  exact congrArg a (C.e.symm_apply_apply x)

variable [D.IsCartanSubalgebra] [E.IsCartanSubalgebra]

theorem rootSpace_map {a : D → ℂ} {v : L} (hv : v ∈ rootSpace D a) :
    C.F v ∈ rootSpace E (fun H ↦ a (C.e.symm H)) := by
  apply (mem_genWeightSpace M _ _).mpr
  intro H
  obtain ⟨n,hn⟩ := (mem_genWeightSpace L a v).mp hv (C.e.symm H)
  let S := toEnd ℂ D L (C.e.symm H) - a (C.e.symm H) • 1
  let T := toEnd ℂ E M H - a (C.e.symm H) • 1
  have h (w : L) : T (C.F w) = C.F (S w) := by
    change ⁅H.val,C.F w⁆ - a (C.e.symm H) • C.F w =
      C.F (⁅(C.e.symm H).val,w⁆ - a (C.e.symm H) • w)
    rw [map_sub,LieEquiv.map_lie,map_smul,← C.eq,LieEquiv.apply_symm_apply]
  have he (m : ℕ) : (T^m) (C.F v) = C.F ((S^m) v) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' T,pow_succ' S,Module.End.mul_apply,Module.End.mul_apply,ih,h]
  refine ⟨n,(he n).trans ?_⟩
  exact (congrArg C.F hn).trans (map_zero _)

variable [FiniteDimensional ℂ L] [FiniteDimensional ℂ M]

/-- Transport of a nonzero root, including the existence of a nonzero root vector. -/
def root (a : D.root) : E.root := by
  let b : E → ℂ := fun H ↦ a.val (C.e.symm H)
  have hn : genWeightSpace M b ≠ ⊥ := by
    obtain ⟨v,hv,h0⟩ := a.val.exists_ne_zero
    have hw : C.F v ∈ genWeightSpace M b := C.rootSpace_map hv
    intro hz
    rw [hz,LieSubmodule.mem_bot] at hw
    exact h0 (C.F.injective (hw.trans (map_zero _).symm))
  refine ⟨⟨b,hn⟩,?_⟩
  have ha : ¬ a.val.IsZero := by simpa [LieSubalgebra.root] using a.property
  suffices h : ¬ (⟨b,hn⟩ : Weight ℂ E M).IsZero by simpa [LieSubalgebra.root] using h
  intro h
  apply ha
  funext x
  have hx : a.val (C.e.symm (C.e x)) = 0 := congrFun h (C.e x)
  rw [LieEquiv.symm_apply_apply] at hx
  exact hx

theorem root_apply (a : D.root) (x : E) :
    (C.root a).val x = a.val (C.e.symm x) := rfl

theorem root_symm (a : D.root) : C.symm.root (C.root a) = a := by
  apply Subtype.ext
  apply Weight.ext
  intro x
  exact congrArg a.val (C.e.symm_apply_apply x)

/-- The induced bijection on roots. -/
def roots : D.root ≃ E.root where
  toFun := C.root
  invFun := C.symm.root
  left_inv := C.root_symm
  right_inv := C.symm.root_symm

/-- Compatibility of the two positive systems under the Cartan isomorphism. -/
def Positive (H : D) (J : E) : Prop :=
  ∀ a : D.root, 0 < (a.val H).re ↔ 0 < ((C.root a).val J).re

theorem Positive.symm {C : CartanTransport D E} {H : D} {J : E} (h : C.Positive H J) :
    C.symm.Positive J H := by
  intro b
  have he : C.root (C.symm.root b) = b := C.symm.root_symm b
  exact (he ▸ (h (C.symm.root b)).symm : _)

theorem map_positive {H : D} {J : E} (h : C.Positive H J) {x : L}
    (hx : x ∈ positiveRootSubalgebra D H) : C.F x ∈ positiveRootSubalgebra E J := by
  change x ∈ (⨆ a : Module.Dual ℂ D, ⨆ (_ : 0 < (a H).re), rootSpace D (a : D → ℂ)) at hx
  change C.F x ∈ (⨆ b : Module.Dual ℂ E, ⨆ (_ : 0 < (b J).re), rootSpace E (b : E → ℂ))
  induction hx using LieSubmodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mem a v hv =>
    by_cases ha : 0 < (a H).re
    · have hm : v ∈ rootSpace D (a : D → ℂ) := by simpa [ha] using hv
      by_cases h0 : v = 0
      · rw [h0,map_zero]; exact zero_mem _
      have hn : genWeightSpace L (a : D → ℂ) ≠ ⊥ := by
        intro hb
        change v ∈ genWeightSpace L (a : D → ℂ) at hm
        rw [hb,LieSubmodule.mem_bot] at hm
        exact h0 hm
      let α : D.root := ⟨⟨a,hn⟩,by
        have he : ¬ (⟨a,hn⟩ : Weight ℂ D L).IsZero := by
          intro hz
          have h₀ : a H = 0 := congrFun hz H
          exact (ne_of_gt ha) (by rw [h₀,Complex.zero_re])
        simpa [LieSubalgebra.root] using he⟩
      have hp : 0 < (C.push a J).re := (h α).mp ha
      apply LieSubmodule.mem_iSup_of_mem (C.push a)
      apply LieSubmodule.mem_iSup_of_mem hp
      exact C.rootSpace_map hm
    · have h0 : v = 0 := by simpa [ha] using hv
      rw [h0,map_zero]
      exact zero_mem _

end CartanTransport
end ClassicalFPP
