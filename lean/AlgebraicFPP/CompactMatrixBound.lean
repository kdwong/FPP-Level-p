import AlgebraicFPP.CompactMatrixGrading
import AlgebraicFPP.GradeBound

/-! The compact highest weight bounds evaluation on every dominant diagonal. -/
noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k I V : Type} [LieRing k] [LieAlgebra ℂ k] [Fintype I] [LinearOrder I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (j : k →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective j)
  (ρ : k →ₗ⁅ℂ⁆ Module.End ℂ V)
  (σ : I → Bool) (r : I → ℝ) (w : I → ℂ)

include hi in
theorem matrix_grade_bound (hc : ∀ X, j X ∈ compact σ)
    (hu : ∀ a b, σ a = σ b → ∃ X, j X = single a b 1)
    (hr : ∀ a b, σ a = σ b → a < b → r b ≤ r a)
    (H : k) (hH : j H = diagonal (fun i ↦ (r i : ℂ))) (v : V)
    (hd : ∀ X (d : I → ℂ), j X = diagonal d → ρ X v = (∑ i, w i * d i) • v)
    (he : ∀ X a b, a < b → j X = single a b 1 → ρ X v = 0)
    (hgen : ∀ T : Submodule ℂ V, v ∈ T → (∀ x y, y ∈ T → ρ x y ∈ T) → ∀ y, y ∈ T) :
    GradeBound (ρ H) (∑ i, w i * (r i : ℂ)).re := by
  apply GradeBound.of_generators ρ H _ v (hd H _ hH) hgen
  intro N hn X
  apply mem_of_matrix_units j hi N X
  intro a b hab
  have hs : σ a = σ b := Classical.byContradiction fun h ↦ hab (hc X a b h)
  obtain ⟨Y,hy⟩ := hu a b hs
  refine ⟨Y,hn Y ?_,hy⟩
  rcases lt_trichotomy a b with h|h|h
  · exact .inr ⟨0,by rw [he Y a b h hy,zero_smul]⟩
  · subst b
    exact .inr ⟨_,hd Y (Pi.single a 1) (by rw [diagonal_single,hy])⟩
  refine .inl ⟨(r a : ℂ) - (r b : ℂ),?_,?_⟩
  · simpa only [Complex.sub_re,Complex.ofReal_re,sub_nonpos] using hr b a hs.symm h
  apply hi
  rw [LieHom.map_lie,hH,hy,map_smul,hy,diagonal_single_bracket]

end UnitarySection

end ClassicalFPP
