import ClassicalFPP.SectionNineIndex
import ClassicalFPP.SectionNineTwist

/-! Restoration of a scalar twist on compact multiplicity spaces in Proposition 9.2. -/
noncomputable section
open Representation
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine

variable {K L V W : Type*} [Group K] [Group L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {m n r : ℕ}

/-- An upper bound by a positive multiple of the source form suffices to
transport a negative definite subspace. The map need not be injective
on the whole multiplicity space. -/
theorem NegativeIndexAtLeast.transfer
    {ρ : Representation ℂ K V} {τ : Representation ℂ K (Fin m → ℂ)}
    {π : Representation ℂ L W} {σ : Representation ℂ L (Fin n → ℂ)}
    {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (h : NegativeIndexAtLeast H ρ τ r)
    (T : τ.IntertwiningMap ρ →ₗ[ℂ] σ.IntertwiningMap π) {c : ℝ}
    (hc : 0 < c) (ht : ∀ f, traceValue B (T f) ≤ c * traceValue H f) :
    NegativeIndexAtLeast B π σ r := by
  obtain ⟨f,hf⟩ := h
  exact ⟨T.comp f,fun x hx ↦ (ht (f x)).trans_lt (mul_neg_of_pos_of_neg hc (hf x hx))⟩

namespace Twisted
variable {ρ : Representation ℂ K V} {π : Representation ℂ K W}
  {τ σ : Representation ℂ K (Fin m → ℂ)} {χ : K → ℂ}
  (D : Twisted χ ρ π) (hτ : ∀ k x, τ k x = χ k • σ k x)

/-- In common coordinates, simultaneous scalar twisting on the compact
type and on the representation preserves the intertwining relation. -/
def pullMultiplicity (hτ : ∀ k x, τ k x = χ k • σ k x) : σ.IntertwiningMap π →ₗ[ℂ] τ.IntertwiningMap ρ where
  toFun f := ⟨D.e.symm.toLinearMap.comp f.toLinearMap,fun k ↦ by
    apply LinearMap.ext
    intro v
    apply D.e.injective
    change D.e (D.e.symm (f (τ k v))) = D.e (ρ k (D.e.symm (f v)))
    rw [D.e.apply_symm_apply, D.relation, D.e.apply_symm_apply, hτ, map_smul]
    exact congrArg (χ k • ·) (LinearMap.congr_fun (f.isIntertwining' k) v)⟩
  map_add' f g := by
    apply IntertwiningMap.ext
    exact LinearMap.ext fun v ↦ map_add D.e.symm (f v) (g v)
  map_smul' a f := by
    apply IntertwiningMap.ext
    exact LinearMap.ext fun v ↦ map_smul D.e.symm a (f v)

include D hτ in
/-- The restored Hermitian form is allowed any positive normalization. -/
theorem negativeIndex {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    {c : ℝ} (hc : 0 < c)
    (he : ∀ w : W, (H (D.e.symm w) (D.e.symm w)).re = c * (B w w).re)
    (h : NegativeIndexAtLeast B π σ r) :
    NegativeIndexAtLeast H ρ τ r := by
  apply h.transfer (D.pullMultiplicity hτ) hc
  intro f
  apply le_of_eq
  rw [traceValue, traceValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ he (f (Pi.single i 1))

end Twisted
end ClassicalFPP.SectionNine
