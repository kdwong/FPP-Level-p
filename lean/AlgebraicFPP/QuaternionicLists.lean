import AlgebraicFPP.AngularOrders

/-! The infinitesimal character and the angular grading in quaternionic type A. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine.TypeC

variable {n : ℕ} {μ : Fin n → ℕ} {u : Fin n → ℝ}

/-- The two shifts are $±(k+1)/2$ in the block of weight $k$.
At $k=0$ these are the shifts of the quaternionic residual factor. -/
def quaternionicSpectrum (μ : Fin n → ℕ) (u : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ u i / 2 + ((μ i : ℝ) + 1) / 2)
    (fun i ↦ u i / 2 - ((μ i : ℝ) + 1) / 2)

def quaternionicGrading (μ : Fin n → ℕ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ if μ i = 0 then 0 else ((μ i : ℝ) + 1) / 2)
    (fun i ↦ if μ i = 0 then 0 else -(((μ i : ℝ) + 1) / 2))

def quaternionicLists (h : SymmetricExponents μ u) :
    AngularLists μ u quaternionicKind (quaternionicSpectrum μ u) (quaternionicGrading μ) where
  paired := h
  slot b i := if b then .inl i else .inr i
  cover := by
    rintro (i|i)
    · exact ⟨true,i,rfl⟩
    · exact ⟨false,i,rfl⟩
  spectrum := by
    intro b i
    cases b <;> by_cases hz : μ i = 0 <;>
      simp [quaternionicSpectrum,quaternionicKind,hz,FactorKind.scale,FactorKind.shift,sub_eq_add_neg]
  angular := by
    intro b i
    cases b <;> by_cases hz : μ i = 0 <;>
      simp [quaternionicGrading,quaternionicKind,hz,FactorKind.center]

theorem quaternionic_opposite (h : SymmetricExponents μ u)
    (z : Fin n ⊕ Fin n → ℝ)
    (hz : ∀ k b i j, z ((quaternionicLists h).data.index k (!b) i) =
      -z ((quaternionicLists h).data.index k b j)) (i : Fin n) :
    z (.inr i) = -z (.inl i) :=
  (quaternionicLists h).opposite z hz i

end ClassicalFPP.SectionNine.TypeC
