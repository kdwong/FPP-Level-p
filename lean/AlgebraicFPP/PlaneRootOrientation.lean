import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExtremalDual
import AlgebraicFPP.PlaneRelativeRoots

/-! The orientation of the two-plane roots in the full Lie algebra. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix


namespace PlaneRotation

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule

open SignedOrder
variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem separates (a : Grade r) : Function.Injective (eigenvalue a.val) := by
  have nz (p : Fin r ⊕ Fin r) : eigenvalue a.val (some p) ≠ 0 := by
    have h (i : Fin r) : a.val i ≠ 0 := by
      intro e
      have he := @a.property (.inl i) (.inr i) (by simp [e])
      contradiction
    cases p <;> simp [eigenvalue,h]
  rintro (_|i) (_|j) he
  · rfl
  · exact ((nz j) he.symm).elim
  · exact ((nz i) he).elim
  exact congrArg some (a.property he)

theorem diagonal_bracket (D : ι → ℂ) (X : Matrix ι ι ℂ) (i j : ι) (hn : X i j ≠ 0)
    {c : ℂ} (h : ⁅Matrix.diagonal D,X⁆ = c • X) : c = D i - D j := by
  have e := congrArg (fun Y : Matrix ι ι ℂ ↦ Y i j) h
  simp only [LieRing.of_associative_ring_bracket,Matrix.sub_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul] at e
  apply mul_right_cancel₀ hn
  rw [sub_mul,mul_comm (D j)]
  exact e.symm

/-- The simultaneous rotation has weights two and minus two on its
own plane and vanishes elsewhere. -/
def angular (s : ι → Spaces r) (z : ι → ℂ) (i : Fin r) (u : ι) : ℂ :=
  if s u = some (.inl i) ∨ s u = some (.inr i) then z u else 0


variable {g A : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] (H : PositiveCartan g)
    (p : LieSubalgebra ℂ g) (hh : H.h ≤ p)
    [AddCommGroup A] [Module ℂ A]

theorem oriented_of_diagonal
    (d : p →ₗ⁅ℂ⁆ End ℂ A) (k : Fin r → H.h)
    (ρ : g →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (a : Grade r) (S : H.h) (s : ι → Spaces r) (z u : ι → ℂ)
    (hc : ∀ X : p, ⁅d (LieSubalgebra.inclusion hh S),d X⁆ = 0)
    (hd : ρ S.val = planeDiagonal s a.val)
    (ht : ∀ i, ρ (k i).val = Matrix.diagonal (angular s z i))
    (he : ρ H.positiveElement.val = Matrix.diagonal u)
    (hz : ∀ i, s i ≠ none → z i = 2 ∨ z i = -2)
    (hu : ∀ i j, s i = s j → s i ≠ none → 0 < (u i - u j).re → 0 < (z i - z j).re) :
    Oriented H p d k := by
  intro α hα X hX hn
  have hn₀ : ρ X.val ≠ 0 := by
    intro h
    have h₀ : X = 0 := Subtype.ext (hi (h.trans (map_zero ρ).symm))
    exact hn ((congrArg d h₀).trans (map_zero _))
  obtain ⟨i,j,hij⟩ : ∃ i j, ρ X.val i j ≠ 0 := by
    by_contra! hm
    exact hn₀ (Matrix.ext hm)
  have entry (Y : H.h) (b : ι → ℂ) (e : ρ Y.val = Matrix.diagonal b) :
      α Y = b i - b j := by
    apply diagonal_bracket _ _ i j hij
    have h : ⁅Y.val,X.val⁆ = α Y • X.val := IsKilling.lie_eq_smul_of_mem_rootSpace hX Y
    rw [← e,← LieHom.map_lie,h,map_smul]
  have hs : α S = 0 := by
    have hb : ⁅LieSubalgebra.inclusion hh S,X⁆ = α S • X :=
      Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hX S)
    have h := hc X
    rw [← LieHom.map_lie,hb,map_smul] at h
    exact (smul_eq_zero.mp h).resolve_right hn
  have hsame : s i = s j := by
    apply separates a
    apply Complex.ofReal_injective
    exact sub_eq_zero.mp ((entry S _ hd).symm.trans hs)
  have hpos : 0 < (u i - u j).re := by rwa [← entry H.positiveElement u he]
  by_cases h₀ : s i = none
  · left
    intro y
    rw [entry (k y) _ (ht y)]
    simp [angular,← hsame,h₀]
  right
  have h₁ := hu i j hsame h₀ hpos
  have hdif : z i - z j = 4 := by
    rcases hz i h₀ with h|h <;> rcases hz j (hsame ▸ h₀) with e|e <;>
      (try norm_num [h,e] at h₁) <;> norm_num [h,e]
  cases hx : s i with
  | none => exact (h₀ hx).elim
  | some v =>
    rcases v with v|v <;>
      refine ⟨v,?_⟩ <;> rw [entry (k v) _ (ht v)] <;>
        simpa [angular,← hsame,hx] using hdif

#print axioms oriented_of_diagonal
end PlaneRotation
end ClassicalFPP.SectionSeven
