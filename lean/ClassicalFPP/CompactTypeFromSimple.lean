import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalFirstLevel

/-! Finite-dimensional simple rational subrepresentations yield compact types. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule TauCeti.Subcomodule
open scoped TensorProduct

namespace ClassicalFPP

/-- A finite-dimensional simple rational representation is isomorphic to a
compact type on a coordinate vector space. -/
theorem exists_compactType_equiv_of_simple
    {A₀ W : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (c : RationalRepresentation A₀ W)
    (hc : letI := c
      Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) W,
        S = ⊥ ∨ S = ⊤) :
    ∃ τ : CompactType A₀, ∃ e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] W,
      (e.toLinearMap.rTensor (ℂ ⊗[ℝ] A₀)).comp τ.action.coact =
        c.coact.comp e.toLinearMap := by
  let n := Module.finrank ℂ W
  let e : (Fin n → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let d := transport c e
  letI := c
  letI := d
  haveI : Nontrivial W := hc.1
  let F := transportHom c e
  have hF : Function.Injective F.toLinearMap := e.injective
  have hd : ∀ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) (Fin n → ℂ),
      S = ⊥ ∨ S = ⊤ := by
    intro S
    rcases hc.2 (S.map F) with hS | hS
    · left
      apply TauCeti.Subcomodule.ext
      intro v
      constructor
      · intro hv
        have hFv := TauCeti.Subcomodule.mem_map_of_mem F hv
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
        obtain ⟨w, hw, hwv⟩ := TauCeti.Subcomodule.mem_map.mp hFv
        exact hF hwv ▸ hw
  let τ : CompactType A₀ := ⟨n, d, e.toEquiv.nontrivial, hd⟩
  refine ⟨τ, e, ?_⟩
  exact F.map_coact

/-- Every finite-dimensional simple rational subrepresentation contributes an
occurring compact type to the ambient representation. -/
theorem exists_compactType_occurs_of_simple_subcomodule
    {A₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RationalRepresentation A₀ V)
    (S : letI := ρ; TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) V)
    (hS : letI := ρ; letI := S.instComodule;
      Nontrivial S ∧ ∀ T : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) S,
        T = ⊥ ∨ T = ⊤) :
    ∃ τ : CompactType A₀, τ.Occurs ρ := by
  letI := ρ
  letI := S.instComodule
  obtain ⟨τ, e, he⟩ := exists_compactType_equiv_of_simple S.instComodule hS
  letI := τ.action
  let f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V :=
    S.subtype.comp ⟨e.toLinearMap, he⟩
  refine ⟨τ, f, ?_⟩
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  obtain ⟨u, hu⟩ := exists_ne (0 : Fin τ.dim → ℂ)
  intro hf
  have hfu : f.toLinearMap u = 0 := by rw [hf]; rfl
  have heu : e u = 0 := by
    apply Subtype.ext
    simpa [f] using hfu
  exact hu (e.injective (heu.trans (map_zero e.toLinearMap).symm))

end ClassicalFPP
