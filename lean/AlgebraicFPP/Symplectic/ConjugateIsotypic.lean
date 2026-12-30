import AlgebraicFPP.Symplectic.ConjugateCompact

/-! Conjugation of an isotypic subspace for the compact group. -/

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactType

variable {A₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V]

local notation "A" => ℂ ⊗[ℝ] A₀

theorem conjugate_isotypic (τ : CompactType A₀) (γ : CoordinateConjugation A)
    (sep : AlgebraicPointsSeparate A) (ρ : RationalRepresentation A₀ V) :
    (τ.conjugated γ sep).isotypic (conjugateCoaction γ ρ sep) ≤
      (τ.isotypic ρ).comap (ConjugateSpace.of V).symm.toLinearMap := by
  let a := ConjugateSpace.of V
  let b := vectorConjugation τ.dim
  letI := ρ
  letI := conjugateCoaction γ ρ sep
  letI := (τ.conjugated γ sep).action
  unfold isotypic
  refine iSup_le fun f ↦ ?_
  let g : (Fin τ.dim → ℂ) →ₗ[ℂ] V :=
    a.symm.toLinearMap.comp (f.toLinearMap.comp b.toLinearMap)
  have hg (v) : a (g v) = f.toLinearMap (b v) := a.apply_symm_apply _
  have hc : g.rTensor A ∘ₗ τ.action.coact = ρ.coact ∘ₗ g := by
    apply colinear_of_algebraicPoints sep
    intro k v
    let p := γ.point (toConv k)
    have h := atPoint_natural p.ofConv f.toLinearMap f.map_coact (b v)
    rw [← hg, conjugateCoaction_atPoint, τ.conjugated_atPoint,
      show γ.point p = toConv k from γ.point_involutive _] at h
    exact a.injective ((hg _).trans h.symm)
  letI := τ.action
  let f₀ : Hom ℂ A (Fin τ.dim → ℂ) V := ⟨g, hc⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, rfl⟩ := b.surjective v
  exact (le_iSup (fun l : Hom ℂ A (Fin τ.dim → ℂ) V ↦ LinearMap.range l.toLinearMap) f₀)
    (show a.symm (f.toLinearMap (b w)) ∈ LinearMap.range f₀.toLinearMap from ⟨w, rfl⟩)

end ClassicalFPP.CompactType
