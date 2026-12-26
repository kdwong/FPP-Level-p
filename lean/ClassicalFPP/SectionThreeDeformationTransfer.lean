import ClassicalFPP.SectionThreeDeformation

noncomputable section

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct InnerProductSpace

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, by simp⟩ : Ray)

variable {K g₀ V F L : Type*} [Group K] [LieRing g₀] [LieAlgebra ℝ g₀]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
  {J : Ray → Type*} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]

local notation "𝔤" => (ℂ ⊗[ℝ] g₀)
local notation "𝒰" => UniversalEnvelopingAlgebra ℂ 𝔤

/-- Theorem 3.12 in a specified normalized compact realization.
The long-operator image equivalence and the fixed-factor decomposition give
constant detecting dimension. The polynomial deformation theorem gives the
residual negative vector. The supplied bottom-layer comparison then gives
indefiniteness on the actual ambient first noncompact level.

The bottom-layer comparison is a hypothesis; this theorem does not assert
or prove Theorem 2.3. -/
theorem deformation_and_bottom_layer_transfer
    (τ : Representation ℂ K F) (μ : Representation ℂ K L) (kV : Representation ℂ K V)
    [IsIrreducible τ] [IsIrreducible μ] [IsSemisimpleRepresentation kV]
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ v, v ≠ 0 → 0 < (bτ v v).re)
    (hiτ : ∀ k x y, bτ (τ k x) (τ k y) = bτ x y)
    (bμ : L →ₗ⋆[ℂ] L →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ v, v ≠ 0 → 0 < (bμ v v).re)
    (hiμ : ∀ k x y, bμ (μ k x) (μ k y) = bμ x y)
    (hkV : ∀ k x y, ⟪kV k x, kV k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (ρ : Ray → 𝒰 →ₐ[ℂ] Module.End ℂ V)
    (A B : 𝔤 → Module.End ℂ V)
    (ha : ∀ t X, ρ t (ι ℂ X) = A X + (t.val : ℂ) • B X)
    (κ : ∀ t, Representation ℂ K (J t)) [∀ t, IsSemisimpleRepresentation (κ t)]
    (σ : ∀ t, 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (J t))
    (hIr : ∀ t, IsSimpleModule (jointActionAlgebra (κ t) (σ t)) (J t))
    (a : K → 𝔤 → 𝔤) (hc : ∀ t k X v, κ t k (σ t X v) = σ t (a k X) (κ t k v))
    (S : Ray → Subrepresentation kV)
    (q : ∀ t, (S t).toRepresentation.IntertwiningMap (κ t))
    (hj : ∀ t (v : isotypic μ kV), v.val ∈ (S t).toSubmodule)
    (hS : ∀ t D x, x ∈ (S t).toSubmodule → ρ t D x ∈ (S t).toSubmodule)
    (hq : ∀ t D (x : (S t).toSubmodule),
      q t ⟨ρ t D x, hS t D x x.property⟩ = lift ℂ (σ t) D (q t x))
    (hU : ∃ v : isotypic μ kV, v ≠ 0)
    {M₀ N₀ T₀ : Type*} [AddCommGroup M₀] [Module ℂ M₀] [FiniteDimensional ℂ M₀]
    [AddCommGroup N₀] [Module ℂ N₀] [AddCommGroup T₀] [Module ℂ T₀]
    (long : Ray → M₀ →ₗ[ℂ] T₀) (fixed : M₀ →ₗ[ℂ] N₀)
    (complement : Ray → N₀ →ₗ[ℂ] T₀)
    (image : ∀ t, (τ.IntertwiningMap (κ t)) ≃ₗ[ℂ] (long t).range)
    (factor : ∀ t, long t = (complement t).comp fixed)
    (injective : ∀ t, Set.InjOn (complement t) fixed.range)
    (H : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hl : ∀ t, (H t).SeparatingLeft)
    (hH : ∀ t k x y, H t (κ t k x) (κ t k y) = H t x y)
    (hAdj : ∀ t D x y, H t (lift ℂ (σ t) D x) y =
      H t x (lift ℂ (σ t) (complexEnvelopingAdjoint g₀ D) y))
    (hnorm : ∀ t (v w : isotypic μ kV),
      H t (q t ⟨v, hj t v⟩) (q t ⟨w, hj t w⟩) = ⟪v.val, w.val⟫_ℂ)
    (Y : g₀) (u : isotypic μ kV) (w : isotypic τ kV)
    (hB : ∀ x y, ⟪B ((1 : ℂ) ⊗ₜ[ℝ] Y) x, y⟫_ℂ = ⟪x, B ((1 : ℂ) ⊗ₜ[ℝ] Y) y⟫_ℂ)
    (hne : ⟪w.val, B ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val⟫_ℂ ≠ 0)
    {A₀ g₁ V₁ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
    [LieAlgebra.IsSemisimple ℝ g₁] [AddCommGroup V₁] [Module ℂ V₁]
    {P : CartanPair A₀ g₁} (X : HarishChandraAction P V₁) (D : CompactWeightData P)
    (HX : X.InvariantHermitianForm) (μX τX : CompactType A₀)
    (hμX : D.IsLowest X.compactAction μX) (hτX : D.IsNeighbor μX τX)
    (bottom : J zeroRay →ₗ[ℂ] V₁) (c : ℝ) (hcnz : c ≠ 0)
    (hbottomU : ∀ v : isotypic μ kV,
      bottom (q zeroRay ⟨v, hj zeroRay v⟩) ∈ μX.isotypic X.compactAction)
    (hbottomT : ∀ v : isotypic τ (κ zeroRay), bottom v ∈ τX.isotypic X.compactAction)
    (hformU : ∀ v : isotypic μ kV,
      (HX.toForm (bottom (q zeroRay ⟨v, hj zeroRay v⟩))
        (bottom (q zeroRay ⟨v, hj zeroRay v⟩))).re =
          c * (H zeroRay (q zeroRay ⟨v, hj zeroRay v⟩)
            (q zeroRay ⟨v, hj zeroRay v⟩)).re)
    (hformT : ∀ v : isotypic τ (κ zeroRay),
      (HX.toForm (bottom v) (bottom v)).re = c * (H zeroRay v v).re) :
    (∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0) ∧
      IndefiniteOn HX.toForm (X.firstNoncompactLevel D) := by
  have hdim := selected_detecting_dimension_constant τ κ long fixed complement image factor injective
  letI : ∀ t, FiniteDimensional ℂ (isotypic τ (κ t)) := fun t ↦ (hdim t).1
  obtain ⟨v, hv⟩ := exists_negative_on_selected_compact_family
    τ μ kV bτ hsτ hpτ hiτ bμ hsμ hpμ hiμ hkV ρ A B ha κ σ hIr a hc S q hj hS hq hU
    (Module.finrank ℂ fixed.range * Module.finrank ℂ F) (fun t ↦ (hdim t).2)
    H hs hl hH hAdj hnorm Y u w hB hne
  refine ⟨⟨v, hv⟩, ?_⟩
  obtain ⟨v₀, hv₀⟩ := hU
  have hv₀' : v₀.val ≠ 0 := fun hz ↦ hv₀ (Subtype.ext hz)
  have hpositive : 0 < (H zeroRay (q zeroRay ⟨v₀, hj zeroRay v₀⟩)
      (q zeroRay ⟨v₀, hj zeroRay v₀⟩)).re := by
    rw [hnorm]
    exact (re_inner_self_pos (𝕜 := ℂ) (x := v₀.val)).mpr hv₀'
  have humem := X.isotypic_le_firstNoncompactLevel D hμX (Or.inl rfl) (hbottomU v₀)
  have hvmem := X.isotypic_le_firstNoncompactLevel D hμX (Or.inr hτX) (hbottomT v)
  rcases lt_or_gt_of_ne hcnz with hcn | hcp
  · refine ⟨bottom v, hvmem, bottom (q zeroRay ⟨v₀, hj zeroRay v₀⟩), humem, ?_, ?_⟩
    · rw [hformT]
      exact mul_pos_of_neg_of_neg hcn hv
    · rw [hformU]
      exact mul_neg_of_neg_of_pos hcn hpositive
  · refine ⟨bottom (q zeroRay ⟨v₀, hj zeroRay v₀⟩), humem, bottom v, hvmem, ?_, ?_⟩
    · rw [hformU]
      exact mul_pos hcp hpositive
    · rw [hformT]
      exact mul_neg_of_pos_of_neg hcp hv

end ClassicalFPP.SectionThree
