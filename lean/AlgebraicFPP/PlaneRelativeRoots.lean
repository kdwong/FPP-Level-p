import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCoroots
import AlgebraicFPP.SpinChamberOperators

/-! Relative root comparison in a weight basis of the defining representation. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r m : ℕ} {l : Fin r → ℕ} {x y : Fin r → ℝ} {h : ℝ} {d : Grade r}
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "I₀" => moving l x h


variable {ι : Type} [DecidableEq ι] [Fintype ι] {a b : Grade r}

/-- On a joint weight basis of the defining representation, let
`s` mark the signed plane of a vector, or `none` for the residual
orthogonal space. Multiplicities of the marked weights are arbitrary. -/
def planeDiagonal (s : ι → Spaces r) (z : Fin r → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (eigenvalue z (s i) : ℂ)

def RelativeWeight (s : ι → Spaces r) (β : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ X : Matrix ι ι ℂ, X ≠ 0 ∧ ∀ z,
    planeDiagonal s z * X - X * planeDiagonal s z = (β z : ℂ) • X

variable {s : ι → Spaces r} {β : (Fin r → ℝ) → ℝ}

theorem RelativeWeight.entry (h : RelativeWeight s β) :
    ∃ i j, ∀ z, β z = eigenvalue z (s i) - eigenvalue z (s j) := by
  obtain ⟨X,hX,h⟩ := h
  obtain ⟨i,j,hn⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! hn
    exact hX (Matrix.ext hn)
  refine ⟨i,j,fun z ↦ ?_⟩
  have he := congrArg (fun Y : Matrix ι ι ℂ ↦ Y i j) (h z)
  simp only [planeDiagonal,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub]
  apply mul_right_cancel₀ hn
  rw [sub_mul,mul_comm (eigenvalue z (s j) : ℂ)]
  exact he.symm

theorem RelativeWeight.crossed (h : RelativeWeight s β) (ha : 0 < β a.val) (hb : β b.val < 0) :
    ∃ i j, Crosses a b i j ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z, β z = c * (w z j - w z i) := by
  obtain ⟨i,j,he⟩ := h.entry
  rw [he,sub_pos] at ha
  rw [he,sub_neg] at hb
  obtain ⟨p,q,hpq,c,hc,hx⟩ := crossed_signed ha hb
  exact ⟨p,q,hpq,c,hc,fun z ↦ (he z).trans (hx z)⟩

theorem Forward.all_relative (h : Forward x a b)
    (hβ : RelativeWeight s β) (ha : 0 < β a.val) (hb : β b.val < 0) :
    0 ≤ β x := by
  obtain ⟨i,j,hw,c,hc,he⟩ := hβ.crossed ha hb
  rw [he]
  exact mul_nonneg hc.le (sub_nonneg.mpr (h i j hw))

theorem equal_on_relative
    (h : ∀ i j, Crosses a b i j → w x j - w x i = w y j - w y i)
    (hβ : RelativeWeight s β) (ha : 0 < β a.val) (hb : β b.val < 0) :
    β x = β y := by
  obtain ⟨i,j,hw,c,_,he⟩ := hβ.crossed ha hb
  rw [he,he,h i j hw]

#print axioms Forward.all_relative
end ClassicalFPP.SectionSeven.SignedOrder
