import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherRow
import AlgebraicFPP.PlaneWallCosts

/-! From the full lowest-type normalization to retention at a short end. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd

variable {I : Type} [Fintype I] {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W]
variable {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}



open PlaneRotation
variable {ι Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {T : ι → End ℂ W} {𝒜 : Set (End ℂ W)}
    {r : ℕ} {l : Fin r → ℕ} {R : Fin r → End ℂ Y} {𝒮 : Set (End ℂ Y)}
    {S : Submodule ℂ W} {ξ : ι → ℂ} {k b : ℕ}


variable [Fintype ι] {u : ι → Fin r} {i : Fin r}
open CompactPlane

/-- Full least weights, allowing independent signs on the other planes.
For restriction to the inducing torus, the odd coordinate contributes
a weight of absolute value at most the first entry of the odd row. -/
def LeastSpin (R : Fin r → End ℂ Y) (u : ι → Fin r) (i : Fin r) (b : ℕ)
    (q : ℝ) (y : ι → ℤ) : Prop :=
  ∀ (z : Fin r → ℤ), Visible R z → ∀ (m : Fin b → ℕ) (w σ : ℝ),
    (∀ h : 0 < b, |σ| ≤ m ⟨0,h⟩ + (1/2:ℝ)) → |w+σ| = |(z i:ℝ)| →
    q^2 + oddNorm (b := b) 0 + ((∑ t, (y t)^2 : ℤ):ℝ) ≤ w^2 + oddNorm m + cost u z

theorem retention [FiniteDimensional ℂ X] (hb : 0 < b)
    (hs : Strings l R) (a₀ : Fin r → ℤˣ)
    (h : Factors T 𝒜 (R ∘ u) 𝒮 (fun t ↦ (stringWeight l a₀ 0 (u t):ℂ)))
    (ht : ∀ t, PreservesRow S D E K (T t)) (ha : ∀ A ∈ 𝒜, PreservesRow S D E K A)
    (hn : ∀ (q : ℝ) (y : ι → ℤ), LeastSpin R u i b q y →
      ∀ p : X →ₗ[ℂ] W, Row F D E K θ (q:ℂ) p →
        (∀ t s, T t (p s) = (y t:ℂ) • p s) → (∀ s, p s ∈ S) → p = 0) :
    Retains S F D E K θ (l i) b := by
  intro w hw p hp hS s
  suffices p = 0 by rw [this,LinearMap.zero_apply]
  by_contra he
  obtain ⟨a,f,hf,hf',hff,eq⟩ := least_row h ht ha hp hS he
  let y := fun t ↦ (a t).val * stringWeight l a₀ 0 (u t)
  refine hff (hn w y ?_ f hf (fun t v ↦ ?_) hf')
  · intro z hz m v σ hσ ev
    have hi : (l i:ℝ) ≤ |v+σ| := by
      rw [ev]
      exact_mod_cast hz.degree hs i
    have cy : ∑ t, (y t)^2 = cost u (stringWeight l a₀ 0) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [y,mul_pow,show (a t).val ^ 2 = 1 by
        rw [sq,← Units.val_mul,Int.units_mul_self];rfl,one_mul]
    rw [cy]
    exact add_le_add (hw _ _ _ _ _ (hσ hb) hi (oddNorm_excess hb m))
      (by exact_mod_cast hz.cost_le hs u a₀)
  simpa only [y,Int.cast_mul] using eq t v

#print axioms retention
end ClassicalFPP.SectionSeven.PlaneEnd
