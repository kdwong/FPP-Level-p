import SharedGK.Modules.Basic
import ClassicalFPP.RationalCochainAction
import ClassicalFPP.ProductInvariantCochains

/-! Change of variables for invariant alternating forms and pullback of mixed tensors. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain
universe u
set_option maxHeartbeats 600000
set_option autoImplicit false

section Transport
variable {C G H V : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
  [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
  [AddCommGroup V] [Module ℂ V]
  (e : G ≃ₗ[ℂ] H) (q : TauCeti.Comodule ℂ C G)
  (c coeff : TauCeti.Comodule ℂ C V) (hc : c = coeff)
  (hC : AlgebraicPointsSeparate C) (n : ℕ)

include hc in
def invariantCochainTransport :
    (pointRepresentation (cochainComodule q c hC n)).invariants ≃ₗ[ℂ]
      (pointRepresentation (cochainComodule (transport q e.symm) coeff hC n)).invariants := by
  let q' := transport q e.symm
  let F := AlternatingMap.domLCongr ℂ V (Fin n) ℂ e
  let R := pointRepresentation (cochainComodule q c hC n)
  let R' := pointRepresentation (cochainComodule q' coeff hC n)
  have htransport (p : C →ₐ[ℂ] ℂ) (z : H) :
      e.symm (atPoint p q' z) = atPoint p q (e.symm z) :=
    (atPoint_natural p e.symm.toLinearMap (transportHom q e.symm).map_coact z).symm
  have hF (p : WithConv (C →ₐ[ℂ] ℂ)) (f : Cochain G V n) :
      R' p (F f) = F (R p f) := by
    change atPoint p.ofConv (cochainComodule q' coeff hC n) (F f) =
      F (atPoint p.ofConv (cochainComodule q c hC n) f)
    rw [← hc, cochainComodule_atPoint, cochainComodule_atPoint]
    apply AlternatingMap.ext
    intro v
    change atPoint p.ofConv c (f (fun i ↦ e.symm (atPoint (p⁻¹).ofConv q' (v i)))) =
      atPoint p.ofConv c (f (fun i ↦ atPoint (p⁻¹).ofConv q (e.symm (v i))))
    simp only [htransport]
  have hmem (f : Cochain G V n) :
      f ∈ R.invariants ↔ F f ∈ R'.invariants := by
    constructor
    · intro hf p
      rw [hF, hf p]
    · intro hf p
      apply F.injective
      rw [← hF]
      exact hf p
  exact F.ofSubmodules R.invariants R'.invariants (by
    ext v
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hmem f).mp hf
    · intro hv
      obtain ⟨f, rfl⟩ := F.surjective v
      exact ⟨f, (hmem f).mpr hv, rfl⟩)

theorem invariantCochainTransport_apply
    (f : (pointRepresentation (cochainComodule q c hC n)).invariants) (v : Fin n → H) :
    (invariantCochainTransport e q c coeff hc hC n f).val v = f.val (e.symm ∘ v) := rfl

end Transport

theorem mixedTensorCochain_pullback {G H N T V W : Type u}
    [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {a b : ℕ}
    {R₁ : Submodule ℂ (Cochain N V a)} {R₂ : Submodule ℂ (Cochain T W b)}
    {S₁ : Submodule ℂ (Cochain G V a)} {S₂ : Submodule ℂ (Cochain H W b)}
    (u₁ : G →ₗ[ℂ] N) (u₂ : H →ₗ[ℂ] T) (E₁ : R₁ ≃ₗ[ℂ] S₁) (E₂ : R₂ ≃ₗ[ℂ] S₂)
    (h₁ : ∀ f x, (E₁ f).val x = f.val (fun i ↦ u₁ (x i)))
    (h₂ : ∀ f x, (E₂ f).val x = f.val (fun i ↦ u₂ (x i)))
    (x : Fin a → G) (y : Fin b → H) (z : R₁ ⊗[ℂ] R₂) :
    mixedTensorCochainEquiv a b (TensorProduct.map S₁.subtype S₂.subtype
      (TensorProduct.congr E₁ E₂ z)) x (exteriorPower.ιMulti ℂ b y) =
    mixedTensorCochainEquiv a b (TensorProduct.map R₁.subtype R₂.subtype z)
      (fun i ↦ u₁ (x i)) (exteriorPower.ιMulti ℂ b (fun i ↦ u₂ (y i))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, AlternatingMap.add_apply, LinearMap.add_apply, hz, hw]
  | tmul f g =>
    simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul,
      mixedTensorCochainEquiv_tmul_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      Submodule.subtype_apply, h₁, h₂]

end ClassicalFPP.LieCochain
