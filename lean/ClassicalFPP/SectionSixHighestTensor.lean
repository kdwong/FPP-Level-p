import ClassicalFPP.SectionSixCompactHighest

/-! Highest vectors in products of compact representations. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}

variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {D : CompactWeightData P} {η ν : Dual ℂ D.h}
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
  {x : V} {y : W}

local notation "lap" => (compactTangentEquiv P).symm

/-- A nonzero highest weight vector, with the action restricted
to a family of compact points. -/
structure HighestTensor (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (D : CompactWeightData P) (ρ : Representation ℂ K V) (x : V) (η : Dual ℂ D.h) : Prop where
  rational : Nonempty (RationalAction κ ρ)
  ne : x ≠ 0
  weight : ∀ H : D.h, HasRegularDifferential κ ((lap) H.val) (fun k ↦ ρ k x) (η H • x)
  positive : ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
    HasRegularDifferential κ ((lap) Y.val) (fun k ↦ ρ k x) 0

def RationalAction.tensor (X : RationalAction κ ρ) (Y : RationalAction κ σ) :
    RationalAction κ (ρ.tprod σ) := by
  let _ := X.action
  let _ := Y.action
  refine ⟨TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) V W, fun k ↦ ?_⟩
  apply TensorProduct.ext'
  intro v w
  change ρ k v ⊗ₜ[ℂ] σ k w = _
  rw [X.atPoint, Y.atPoint]
  exact (atPoint_tensor (κ k).ofConv X.action Y.action v w).symm

theorem pure_nonzero (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  intro h
  have hh := congrArg ((TensorProduct.lid ℂ W).toLinearMap.comp (d.rTensor W)) h
  exact hy (by simpa [hd] using hh)

namespace HighestTensor

theorem tensor (h : HighestTensor κ D ρ x η) (h' : HighestTensor κ D σ y ν) :
    HighestTensor κ D (ρ.tprod σ) (x ⊗ₜ[ℂ] y) (η + ν) := by
  obtain ⟨X⟩ := h.rational
  obtain ⟨Y⟩ := h'.rational
  refine ⟨⟨X.tensor Y⟩, pure_nonzero h.ne h'.ne, ?_, ?_⟩
  · intro T
    have ht := (h.weight T).tensor (h'.weight T)
    simp only [map_one, Module.End.one_apply, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul] at ht
    rw [← TensorProduct.add_tmul, ← add_smul] at ht
    rw [LinearMap.add_apply, TensorProduct.smul_tmul']
    exact ht
  intro Z
  have ht := (h.positive Z).tensor (h'.positive Z)
  simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero] at ht
  exact ht

theorem projected (h : HighestTensor κ D ρ x η)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    {τ : CompactType A} (F : ρ.IntertwiningMap (typeAt κ τ)) (hf : F x ≠ 0) :
    D.IsHighestWeight τ η := by
  have hr : ρ.comp (rotate 1) = ρ := MonoidHom.ext (fun k ↦ by
    change ρ ((1 : K)⁻¹ * k * 1) = ρ k
    simp)
  refine (isHighestWeight_iff_compactRationalLieAction D τ η).mpr
    ⟨F x, hf, ?_, ?_⟩
  · intro T
    have hh := projected_differential (ρ := ρ) (τ := τ) (v := x) (a := η T)
      1 hs F T.val (by rw [hr]; exact h.weight T)
    simpa only [map_one, Module.End.one_apply] using hh
  intro Y
  have hh := projected_differential (ρ := ρ) (τ := τ) (v := x) (a := 0)
    1 hs F Y.val (by rw [hr, zero_smul]; exact h.positive Y)
  simpa only [map_one, Module.End.one_apply, zero_smul] using hh

end HighestTensor
end ClassicalFPP.SectionSix
