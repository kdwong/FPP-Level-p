import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneProductWeight

/-! Restriction to simultaneous weights of the two compact rows. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 690000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
namespace CompactPlane
variable {r : ℕ} {l : Fin r → ℕ}
  {V X Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

variable {j : Fin r} {T : Fin r → End ℂ Y} {S : Fin r → End ℂ W}
    {R : Fin r → End ℂ X} {f : Y →ₗ[ℂ] W}
    (hl : ∀ i, 2 ≤ l i) (A : WeightSpan l j T)

include A in
theorem WeightSpan.range (hf : ∀ i y, S i (f y) = f (T i y))
    (z : Fin r → ℤ) {w : W} (hw : w ∈ LinearMap.range f) (hn : w ≠ 0)
    (hz : ∀ i, S i w = (z i:ℂ) • w) : Nonempty (PairedWeight l {j} z) := by
  obtain ⟨y,rfl⟩ := hw
  obtain ⟨p,hp⟩ := joint S (fun i ↦ (z i:ℂ)) Finset.univ
  have h : p.comp f ≠ 0 := by
    intro he
    have hv := LinearMap.congr_fun he y
    rw [LinearMap.comp_apply,hp _ _ hz,if_pos (by simp),LinearMap.zero_apply] at hv
    exact hn hv
  obtain ⟨q,v,hv,hne,hq⟩ := A _ h
  have hs : ∀ i, S i (f v) = q i • f v := fun i ↦ by rw [hf,hv,map_smul]
  have heq : ∀ i ∈ Finset.univ, q i = (z i:ℂ) := by
    by_contra hh
    exact hne ((hp q _ hs).trans (if_neg hh))
  exact hq _ (fun i ↦ heq i (Finset.mem_univ i))

/-- Decomposition of a nonzero inducing coefficient by signed string indices. -/
def Strings (l : Fin r → ℕ) (R : Fin r → End ℂ X) : Prop :=
  ∀ x : X, x ≠ 0 → ∃ (a : Fin r → ℤˣ) (n : Fin r → ℕ) (p : End ℂ X),
    p x ≠ 0 ∧ ∀ i y, p (R i y) = (stringWeight l a n i : ℂ) • p y

theorem no_raise (z : Fin r → ℤ) (H : Polytope l {j} z)
    (a : Fin r → ℤˣ) (n : Fin r → ℕ) (hz : z = stringWeight l a n) : n = 0 := by
  subst z
  have he := H Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,initialAxes_self,allowance_singleton,if_pos j.isLt] at he
  simp only [string_abs,Finset.sum_add_distrib,← Finset.mul_sum] at he
  funext k
  have hm : (n k:ℤ) ≤ ∑ i, (n i:ℤ) :=
    Finset.single_le_sum (f := fun i ↦ (n i:ℤ)) (fun _ _ ↦ by positivity) (Finset.mem_univ _)
  change n k = 0
  omega

include A hl in
theorem WeightSpan.detect (p : Y →ₗ[ℂ] X) (hp : p ≠ 0)
    (he : ∀ i y, R i (p y) = p (T i y)) (h : Strings l R) :
    ∃ (a : Fin r → ℤˣ) (v : Y), p v ≠ 0 ∧
      ∀ i, T i v = (stringWeight l a 0 i:ℂ) • v := by
  obtain ⟨q,v,hv,hn,hq⟩ := A p hp
  obtain ⟨a,n,g,hg,hg'⟩ := h _ hn
  have heq (i) : q i = (stringWeight l a n i:ℂ) := by
    have e := hg' i (p v)
    rw [he,hv,map_smul,map_smul] at e
    exact smul_left_injective ℂ hg e
  have hz := (hq _ heq).some.polytope hl
  have := no_raise _ hz a n rfl
  subst n
  exact ⟨a,v,hn,fun i ↦ by rw [hv,heq]⟩

#print axioms WeightSpan.detect
#print axioms WeightSpan.range
end CompactPlane
end ClassicalFPP.SectionSeven
