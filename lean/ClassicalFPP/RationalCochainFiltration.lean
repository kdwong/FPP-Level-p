import ClassicalFPP.RationalCochainAction
import ClassicalFPP.LieCochainFiltration

noncomputable section

open ClassicalFPP.RationalComodule WithConv

namespace ClassicalFPP.LieCochain

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-- A map preserving a subspace cannot increase the number of transverse arguments. -/
theorem outsideCount_map_le (L : Submodule ℂ W) (D : W →ₗ[ℂ] W)
    (hD : ∀ x ∈ L, D x ∈ L) {n : ℕ} (v : Fin n → W) :
    outsideCount L (D ∘ v) ≤ outsideCount L v := by
  classical
  rw [outsideCount_eq_card, outsideCount_eq_card]
  let t : {k : Fin n // D (v k) ∉ L} → {k : Fin n // v k ∉ L} :=
    fun k ↦ ⟨k.val, fun hk ↦ k.property (hD _ hk)⟩
  apply Fintype.card_le_of_injective t
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : {k : Fin n // v k ∉ L} ↦ z.val) h

/-- Cochains annihilating every tuple with an argument in the indicated subspace. -/
def horizontalCochains (H : Submodule ℂ W) (n : ℕ) : Submodule ℂ (Cochain W V n) where
  carrier := {f | ∀ (v : Fin n → W) (k : Fin n), v k ∈ H → f v = 0}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun hf hg v k hk ↦ by
    simp only [AlternatingMap.add_apply, hf v k hk, hg v k hk, add_zero]
  smul_mem' := fun a _ hf v k hk ↦ by
    simp only [AlternatingMap.smul_apply, hf v k hk, smul_zero]

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ W]
  (d : TauCeti.Comodule ℂ B W) (c : TauCeti.Comodule ℂ B V) (hB : AlgebraicPointsSeparate B)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rational point actions preserve the transverse filtration of a stable subspace. -/
theorem cochainComodule_atPoint_mem_filtration (L : Submodule ℂ W)
    (hL : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ L → atPoint p d x ∈ L)
    {n r : ℕ} {f : Cochain W V n} (hf : f ∈ transverseCochainFiltration L n r)
    (p : WithConv (B →ₐ[ℂ] ℂ)) :
    atPoint p.ofConv (cochainComodule d c hB n) f ∈ transverseCochainFiltration L n r := by
  intro v hv
  rw [cochainComodule_atPoint]
  change atPoint p.ofConv c (f ((atPoint (p⁻¹).ofConv d) ∘ v)) = 0
  rw [hf _ ((outsideCount_map_le L (atPoint (p⁻¹).ofConv d) (hL (p⁻¹).ofConv) v).trans_lt hv), map_zero]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rational point actions preserve horizontality for a stable subspace. -/
theorem cochainComodule_atPoint_mem_horizontal (H : Submodule ℂ W)
    (hH : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ H → atPoint p d x ∈ H)
    {n : ℕ} {f : Cochain W V n} (hf : f ∈ horizontalCochains H n)
    (p : WithConv (B →ₐ[ℂ] ℂ)) :
    atPoint p.ofConv (cochainComodule d c hB n) f ∈ horizontalCochains H n := by
  intro v k hk
  rw [cochainComodule_atPoint]
  change atPoint p.ofConv c (f ((atPoint (p⁻¹).ofConv d) ∘ v)) = 0
  rw [hf _ k (hH (p⁻¹).ofConv _ hk), map_zero]

/-- The horizontal part of a transverse filtration term is a rational subcomodule. -/
abbrev horizontalTransverseSubcomodule (H L : Submodule ℂ W)
    (hH : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ H → atPoint p d x ∈ H)
    (hL : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ L → atPoint p d x ∈ L) (n r : ℕ) :
    letI := cochainComodule d c hB n
    TauCeti.Subcomodule ℂ B (Cochain W V n) :=
  subcomoduleOfAlgebraicPoints hB (cochainComodule d c hB n)
    (horizontalCochains H n ⊓ transverseCochainFiltration L n r) (by
      intro p f hf
      exact ⟨cochainComodule_atPoint_mem_horizontal d c hB H hH hf.1 (toConv p),
        cochainComodule_atPoint_mem_filtration d c hB L hL hf.2 (toConv p)⟩)

end ClassicalFPP.LieCochain
