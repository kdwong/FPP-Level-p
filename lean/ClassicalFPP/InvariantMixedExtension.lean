import ClassicalFPP.RationalMixedRestriction
import ClassicalFPP.MixedCochainExtension

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W N V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup V] [Module ℂ V]
  (L : Submodule ℂ W) (i : N →ₗ[ℂ] W) (s : (W ⧸ L) →ₗ[ℂ] W)
  (dW : TauCeti.Comodule ℂ B W) (dN : TauCeti.Comodule ℂ B N)
  (dT : TauCeti.Comodule ℂ B (W ⧸ L)) (c : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)
  (hq : (L.mkQ.rTensor B).comp dW.coact = dT.coact.comp L.mkQ)
  (hi : (i.rTensor B).comp dN.coact = dW.coact.comp i)
  (hL : ∀ x, i x ∈ L) (hs : ∀ y, L.mkQ (s y) = y)

local instance invariantExtensionExteriorFinite (r : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^r (W ⧸ L)) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (W ⧸ L)).exteriorPower r)

include hq hi hL hs in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Averaging supplies an invariant horizontal extension in the prescribed filtration term. -/
theorem exists_invariant_horizontal_mixed_extension
    (H : Submodule ℂ W) (hHL : H ≤ L)
    (hH : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ H → atPoint p dW x ∈ H)
    (hLS : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ L → atPoint p dW x ∈ L)
    (p : W →ₗ[ℂ] N) (hpi : ∀ x, p (i x) = x) (hps : ∀ y, p (s y) = 0)
    (hpH : ∀ x ∈ H, p x = 0)
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (a r : ℕ) (g : Cochain N ((⋀[ℂ]^r (W ⧸ L)) →ₗ[ℂ] V) a)
    (hg : (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a).coact g =
      g ⊗ₜ[ℂ] (1 : B)) :
    ∃ f : Cochain W V (a + r), f ∈ horizontalCochains H (a + r) ∧
      f ∈ transverseCochainFiltration L (a + r) r ∧
      (cochainComodule dW c hB (a + r)).coact f = f ⊗ₜ[ℂ] (1 : B) ∧
      mixedCochainRestriction i s a r f = g := by
  let _ := cochainComodule dW c hB (a + r)
  let S := horizontalTransverseSubcomodule dW c hB H L hH hLS (a + r) r
  let _ := S.instComodule
  let R := (mixedCochainRestriction i s a r).comp S.carrier.subtype
  let C := cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a
  have hR : (R.rTensor B).comp S.instComodule.coact = C.coact.comp R :=
    mixedCochainRestriction_colinear_on_subcomodule L i s dW dN dT c hB hq hi hL hs a r S
      (fun _ h ↦ h.2)
  let f₀ := mixedCochainExtension p L.mkQ a r g
  have hqH (x : W) (hx : x ∈ H) : L.mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero L).mpr (hHL hx)
  have hf₀ : f₀ ∈ S.carrier :=
    ⟨mixedCochainExtension_horizontal p L.mkQ a r H hpH hqH g,
      mixedCochainExtension_mem_filtration p L.mkQ a r L
        (fun x hx ↦ (Submodule.Quotient.mk_eq_zero L).mpr hx) g⟩
  have hR₀ : R ⟨f₀, hf₀⟩ = g :=
    mixedCochainRestriction_extension p L.mkQ a r i s hpi hps
      (fun x ↦ (Submodule.Quotient.mk_eq_zero L).mpr (hL x)) hs g
  obtain ⟨f, hf, hfg⟩ := CompactHecke.exists_invariant_preimage_of_mem_range
    S.instComodule C hB integral hIntegral h₁ R hR g hg ⟨⟨f₀, hf₀⟩, hR₀⟩
  refine ⟨f.val, f.property.1, f.property.2, ?_, hfg⟩
  have h := S.subtype.map_coact_apply f
  change S.carrier.subtype.rTensor B (S.instComodule.coact f) =
    (cochainComodule dW c hB (a + r)).coact f.val at h
  rw [hf, LinearMap.rTensor_tmul] at h
  exact h.symm

end ClassicalFPP.LieCochain
