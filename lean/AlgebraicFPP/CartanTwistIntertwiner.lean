import AlgebraicFPP.HCHermitianCriterion
import ClassicalFPP.PairSubquotients

/-! Intertwiners of algebraic Harish-Chandra modules with a Cartan twist. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.HarishChandra
open ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 450000

universe u

variable {A g : Type u} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {Q : GKCoordinates A g} [Q.Presentation]

/-- A nonzero map between two simple joint modules, equivariant for the
compact action and intertwining the Lie actions through a surjection of
the Lie algebra, is bijective. -/
theorem bijective_of_twisted_intertwiner (X Y : Representations.{u} Q)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (θ : g → g)
    (hθ : Function.Surjective θ) (f : X.V →ₗ[ℂ] Y.V) (hf : f ≠ 0)
    (hc : Y.coaction.coact.comp f = (f.rTensor A).comp X.coaction.coact)
    (hL : ∀ z v, f (X.action z v) = Y.action (θ z) (f v)) :
    Function.Bijective f := by
  letI := X.coaction
  letI := Y.coaction
  let F : TauCeti.Comodule.Hom ℂ A X.V Y.V := ⟨f, hc.symm⟩
  let K := RationalComodule.kernel F
  have hK : ∀ z v, v ∈ K → X.action z v ∈ K := by
    intro z v hv
    change f v = 0 at hv
    change f (X.action z v) = 0
    rw [hL, hv, map_zero]
  have hR : ∀ z v, v ∈ F.range → Y.action z v ∈ F.range := by
    intro z v hv
    obtain ⟨x, rfl⟩ := TauCeti.Comodule.Hom.mem_range.mp hv
    obtain ⟨y, rfl⟩ := hθ z
    exact TauCeti.Comodule.Hom.mem_range.mpr ⟨X.action y x, hL y x⟩
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rcases hX.2 K hK with h | h
    · have hm : x ∈ K := hx
      simpa only [h, TauCeti.Subcomodule.mem_bot] using hm
    · exfalso
      apply hf
      apply LinearMap.ext
      intro v
      have hm : v ∈ K := h ▸ TauCeti.Subcomodule.mem_top v
      exact hm
  · rcases hY.2 F.range hR with h | h
    · exfalso
      apply hf
      apply LinearMap.ext
      intro x
      have hm : f x ∈ F.range := TauCeti.Comodule.Hom.mem_range.mpr ⟨x, rfl⟩
      simpa only [h, TauCeti.Subcomodule.mem_bot, LinearMap.zero_apply] using hm
    · intro v
      have hm : v ∈ F.range := h ▸ TauCeti.Subcomodule.mem_top v
      exact TauCeti.Comodule.Hom.mem_range.mp hm

variable {g₀ : Type u} [LieRing g₀] [LieAlgebra ℝ g₀]
  {R : GKCoordinates A (ℂ ⊗[ℝ] g₀)} [R.Presentation]

/-- The infinitesimal intertwining relation for a real Lie algebra
extends to its complexification. -/
theorem extend_real_intertwiner (X Y : Representations.{u} R)
    (θ : g₀ →ₗ[ℝ] g₀) (f : X.V →ₗ[ℂ] Y.V)
    (h : ∀ z v, f (X.action (1 ⊗ₜ[ℝ] z) v) = Y.action (1 ⊗ₜ[ℝ] θ z) (f v))
    (z : ℂ ⊗[ℝ] g₀) (v : X.V) :
    f (X.action z v) = Y.action (θ.baseChange ℂ z) (f v) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul c z =>
    have ht (x : g₀) : c ⊗ₜ[ℝ] x = c • (1 ⊗ₜ[ℝ] x) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, ht z, ht (θ z), map_smul, LinearMap.smul_apply,
      map_smul, map_smul, LinearMap.smul_apply, h]

end ClassicalFPP.ABPTV
