import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.CompactQuotientHighestWeight
import ClassicalFPP.RationalComoduleProduct

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Subcomodule Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP

universe u

/-- A finite-dimensional simple rational Levi representation has a compact
Levi type on a coordinate vector space, isomorphic to the given
representation by the original rational coaction. -/
theorem exists_leviCompactType_equiv_of_simple
    {B W : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (c : TauCeti.Comodule ℂ B W)
    (hc : letI := c
      Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤) :
    ∃ τ : LeviCompactType B, ∃ e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] W,
      (e.toLinearMap.rTensor B).comp τ.action.coact = c.coact.comp e.toLinearMap := by
  let n := Module.finrank ℂ W
  let e : (Fin n → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let d := transport c e
  letI := c
  letI := d
  haveI : Nontrivial W := hc.1
  let F := transportHom c e
  have hF : Function.Injective F.toLinearMap := e.injective
  have hd : ∀ S : TauCeti.Subcomodule ℂ B (Fin n → ℂ), S = ⊥ ∨ S = ⊤ := by
    intro S
    rcases hc.2 (S.map F) with hS | hS
    · left
      apply TauCeti.Subcomodule.ext
      intro v
      constructor
      · intro hv
        have hFv := mem_map_of_mem F hv
        rw [hS, mem_bot] at hFv
        apply mem_bot.mpr
        apply hF
        exact hFv.trans (map_zero F.toLinearMap).symm
      · intro hv
        exact (mem_bot.mp hv) ▸ S.carrier.zero_mem
    · right
      apply TauCeti.Subcomodule.ext
      intro v
      constructor
      · intro _
        exact mem_top v
      · intro _
        have hFv : F v ∈ S.map F := by rw [hS]; exact mem_top _
        obtain ⟨w, hw, hwv⟩ := mem_map.mp hFv
        exact hF hwv ▸ hw
  let τ : LeviCompactType B := ⟨n, d, e.toEquiv.nontrivial, hd⟩
  refine ⟨τ, e, ?_⟩
  exact F.map_coact

/-- A prescribed highest vector in a simple rational Levi representation
determines an actual irreducible Levi type with the same weight. -/
theorem BottomLayerCartan.exists_leviCompactType_of_simple_highest
    {A₀ B g₀ W : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
    {D : CompactWeightData P} (C : BottomLayerCartan D Q)
    (c : TauCeti.Comodule ℂ B W)
    (hc : letI := c
      Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤)
    (μ : C.Weight) (hμ : C.HasLeviHighestWeight c μ) :
    ∃ τ : LeviCompactType B, C.IsLeviHighestWeight τ μ ∧
      ∃ e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] W,
        (e.toLinearMap.rTensor B).comp τ.action.coact = c.coact.comp e.toLinearMap := by
  obtain ⟨τ, e, he⟩ := exists_leviCompactType_equiv_of_simple c hc
  letI := c
  letI := τ.action
  let f : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) W := ⟨e.toLinearMap, he⟩
  obtain ⟨v, hv, hcart, hpos⟩ := hμ
  let w := e.symm v
  have hw : w ≠ 0 := by
    intro hz
    apply hv
    calc
      v = e (e.symm v) := (e.apply_symm_apply v).symm
      _ = 0 := by rw [show e.symm v = 0 from hz, map_zero]
  have hcart' (H : D.h) :
      lieAction (B := B) (Fin τ.dim → ℂ) (C.tangent H) w = μ H • w := by
    apply e.injective
    calc
      e (lieAction (B := B) (Fin τ.dim → ℂ) (C.tangent H) w) =
          lieAction (B := B) W (C.tangent H) (e w) :=
        (differential_natural (C.tangent H) f w).symm
      _ = μ H • e w := by rw [e.apply_symm_apply]; exact hcart H
      _ = e (μ H • w) := (e.toLinearMap.map_smul (μ H) w).symm
  have hpos' (Y : AlgebraicGroupLieAlgebra ℂ B)
      (hY : Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) :
      lieAction (B := B) (Fin τ.dim → ℂ) Y w = 0 := by
    apply e.injective
    calc
      e (lieAction (B := B) (Fin τ.dim → ℂ) Y w) =
          lieAction (B := B) W Y (e w) := (differential_natural Y f w).symm
      _ = 0 := by rw [e.apply_symm_apply]; exact hpos Y hY
      _ = e 0 := (map_zero e.toLinearMap).symm
  refine ⟨τ, ?_, e, he⟩
  change C.HasLeviHighestWeight τ.action μ
  exact ⟨w, hw, hcart', hpos'⟩

end ClassicalFPP
