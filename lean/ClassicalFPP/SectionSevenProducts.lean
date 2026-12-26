import ClassicalFPP.SectionSevenContinuation

/-! Passage from local compact restrictions to the multiplicity spaces
of the selected family. The intermediate multiplicity spaces need
not be identified in advance. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionSeven

/-- A condition on a local compact branch together with the real
parameter of the corresponding rank-one operator. -/
abbrev Branches := LocalOperator → ℝ → Prop

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {Φ : Branches}

/-- The contributing compact coefficients separate points. In each
coordinate the map is restriction of the continued local operator. -/
def OnBranches (Φ : Branches) (A : M →ₗ[ℂ] N) : Prop :=
  ∀ x : M, x ≠ 0 → ∃ (D : LocalOperator) (u : ℝ) (p : M →ₗ[ℂ] D.F) (q : N →ₗ[ℂ] D.F),
    Φ D u ∧ p x ≠ 0 ∧ ∀ y, D.Value u (p y) (q (A y))

theorem OnBranches.injective {A : M →ₗ[ℂ] N} (h : OnBranches Φ A)
    (hr : ∀ D u, Φ D u → D.Regular u) : Function.Injective A := by
  intro x y hxy
  by_contra hne
  obtain ⟨D, u, p, q, hd, hp, hq⟩ := h (x - y) (sub_ne_zero.mpr hne)
  exact (hr D u hd).nonzero (hq (x-y)) hp (by rw [map_sub, hxy, sub_self, map_zero])

/-- Finite compositions of local restrictions, allowing changes of
coordinates between successive factorizations. -/
inductive Factors (Φ : Branches) :
    {M N : Type} → [AddCommGroup M] → [Module ℂ M] → [AddCommGroup N] → [Module ℂ N] →
    (M →ₗ[ℂ] N) → Prop
  | equiv {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (e : M ≃ₗ[ℂ] N) : Factors Φ e.toLinearMap
  | step {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      {A : M →ₗ[ℂ] N} (h : OnBranches Φ A) : Factors Φ A
  | comp {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      {L : Type} [AddCommGroup L] [Module ℂ L]
      {A : M →ₗ[ℂ] N} {B : N →ₗ[ℂ] L} (hB : Factors Φ B) (hA : Factors Φ A) :
      Factors Φ (B.comp A)

theorem Factors.injective {A : M →ₗ[ℂ] N} (F : Factors Φ A)
    (hr : ∀ D u, Φ D u → D.Regular u) : Function.Injective A := by
  induction F with
  | equiv e => exact e.injective
  | step h => exact h.injective hr
  | comp _ _ hB hA => exact hB.comp hA

/-- The same coordinate in two opposite orders. The two local types
are identified by the chosen equivalence of their underlying spaces. -/
def TwoOrders (Φ : Branches) (A : M →ₗ[ℂ] N) (B : N →ₗ[ℂ] M) : Prop :=
  ∀ x : M, x ≠ 0 → ∃ (D E : LocalOperator) (u : ℝ) (e : D.F ≃ₗ[ℂ] E.F)
    (p : M →ₗ[ℂ] D.F) (q : N →ₗ[ℂ] D.F), Φ D u ∧ Φ E (-u) ∧ p x ≠ 0 ∧
    (∀ y, D.Value u (p y) (q (A y))) ∧ ∀ z, E.Value (-u) (e (q z)) (e (p (B z)))

theorem TwoOrders.leftInverse {A : M →ₗ[ℂ] N} {B : N →ₗ[ℂ] M}
    (h : TwoOrders Φ A B) (hn : ∀ D u, Φ D u → D.Normalized) :
    Function.LeftInverse B A := by
  intro x
  by_contra hne
  obtain ⟨D, E, u, e, p, q, hd, he, hp, ha, hb⟩ := h _ (sub_ne_zero.mpr hne)
  have eq := e.injective ((hn E _ he).value (hb (A x)))
  exact hp (by rw [map_sub, eq, (hn D _ hd).value (ha x), sub_self])

/-- A finite sequence of sorting transpositions in the two directions. -/
inductive Sorting (Φ : Branches) :
    {M N : Type} → [AddCommGroup M] → [Module ℂ M] → [AddCommGroup N] → [Module ℂ N] →
    (M →ₗ[ℂ] N) → (N →ₗ[ℂ] M) → Prop
  | equiv {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (e : M ≃ₗ[ℂ] N) : Sorting Φ e.toLinearMap e.symm.toLinearMap
  | step {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      {A : M →ₗ[ℂ] N} {B : N →ₗ[ℂ] M} (h : TwoOrders Φ A B) (k : TwoOrders Φ B A) :
      Sorting Φ A B
  | comp {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      {L : Type} [AddCommGroup L] [Module ℂ L]
      {A : M →ₗ[ℂ] N} {A' : N →ₗ[ℂ] M} {B : N →ₗ[ℂ] L} {B' : L →ₗ[ℂ] N}
      (hB : Sorting Φ B B') (hA : Sorting Φ A A') : Sorting Φ (B.comp A) (A'.comp B')

namespace Sorting

variable {A : M →ₗ[ℂ] N} {B : N →ₗ[ℂ] M}

theorem inverse (F : Sorting Φ A B) (hn : ∀ D u, Φ D u → D.Normalized) :
    Function.LeftInverse B A ∧ Function.LeftInverse A B := by
  induction F with
  | equiv e => exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩
  | step h k => exact ⟨h.leftInverse hn, k.leftInverse hn⟩
  | comp _ _ hB hA => exact ⟨hB.1.comp hA.1, hA.2.comp hB.2⟩

def equivalence (F : Sorting Φ A B) (hn : ∀ D u, Φ D u → D.Normalized) : M ≃ₗ[ℂ] N :=
  { A with invFun := B
           left_inv := (F.inverse hn).1
           right_inv := (F.inverse hn).2 }

end Sorting
end ClassicalFPP.SectionSeven
