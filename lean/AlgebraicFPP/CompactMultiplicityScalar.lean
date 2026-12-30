import ClassicalFPP.HermitianComparison
import ClassicalFPP.SectionNineIndex

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate MonoidAlgebra Classical
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace ClassicalFPP.SectionNine

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {τ : Representation ℂ K W} [IsIrreducible τ] {ρ : Representation ℂ K V}
    (p : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hi : ∀ k x y, p (τ k x) (τ k y) = p x y)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ k x y, H (ρ k x) (ρ k y) = H x y)
include hp hpos hi hH

/-- The pairing between any two copies of a compact irreducible is
a scalar multiple of the fixed positive form on that irreducible. -/
theorem multiplicity_scalar (f g : τ.IntertwiningMap ρ) :
    ∃ c : ℂ, ∀ x y, H (f x) (g y) = c * p x y := by
  let : InnerProductSpace.Core ℂ W := positiveHermitianCore p hp hpos
  let : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore inferInstance
  let B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := (H.compl₂ g.toLinearMap).comp f.toLinearMap
  have hB (k x y) : B (τ k x) (τ k y) = B x y := by
    change H (f (τ k x)) (g (τ k y)) = H (f x) (g y)
    rw [f.isIntertwining, g.isIntertwining, hH]
  let T := pairingIntertwiner τ τ hi B hB
  let I := IntertwiningMap.id τ
  have hI : I ≠ 0 := by
    have : Nontrivial W := IsSimpleModule.nontrivial ℂ[K] τ.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact fun h ↦ hv (DFunLike.congr_fun h v)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' I hI).mp
    (IsIrreducible.finrank_intertwiningMap_self τ) T
  refine ⟨conj a,fun x y ↦ ?_⟩
  have he := pairingIntertwiner_eval τ τ hi B hB x y
  change inner ℂ (T x) y = H (f x) (g y) at he
  rw [← ha] at he
  change inner ℂ (a • x) y = H (f x) (g y) at he
  rw [inner_smul_left] at he
  exact he.symm

end ClassicalFPP.SectionNine
