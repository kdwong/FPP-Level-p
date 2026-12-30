import AlgebraicFPP.CompactSubgroupRealization
import AlgebraicFPP.Symplectic.CompactHaar

/-! Positive normalized integration invariant under every real algebraic
point of a closed subgroup of a compact real group. -/

noncomputable section
open WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule CompactMultiplicity

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (K : CompactRealization A) (r : A →ₐc[ℝ] B)
local notation "C" => ℂ ⊗[ℝ] B
local notation "δ" => CoordinateConjugation.complexification B
local notation "ρ" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
local notation "ε" => complexPointHom B

theorem restrict_complex_point (k : WithConv (B →ₐ[ℝ] ℝ)) :
    ∃ u : WithConv (A →ₐ[ℝ] ℝ),
      (ε k).ofConv.comp (ρ).toAlgHom = (complexPointHom A u).ofConv := by
  refine ⟨toConv (k.ofConv.comp r.toAlgHom),AlgHom.ext fun x ↦ ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul z x => rfl

include K in
theorem closed_regular_integral (hs : Function.Surjective (ρ))
    (h : SeparatingPointFamily (fun k : WithConv (B →ₐ[ℝ] ℝ) ↦ (ε k).ofConv)) :
    ∃ Λ : C →ₗ[ℂ] ℂ, Λ 1 = 1 ∧
      (∀ k a, Λ (atPoint (ε k).ofConv (inferInstance : TauCeti.Comodule ℂ C C) a) = Λ a) ∧
      (∀ a, Λ ((δ).equiv a) = conj (Λ a)) ∧ (∀ a ≠ 0, 0 < (Λ ((δ).equiv a * a)).re) := by
  have hb : AlgebraicPointsSeparate C := fun a b h' ↦ h a b fun k ↦ h' (ε k).ofConv
  obtain ⟨L⟩ := K.real_subgroup r hs hb
  obtain ⟨Λ,hΛ,_,ht,hr,hp⟩ := exists_positive_compact_integral (δ)
    L.complexPoints L.regular L.separating
    (fun k ↦ complexificationConjugation_fixed_realPoint (L.point k).ofConv)
  refine ⟨Λ,hΛ,?_,hr,hp⟩
  intro k a
  obtain ⟨u,rfl⟩ := L.point_onto k
  exact ht u a

end ClassicalFPP.ABPTV.CompactRealization
