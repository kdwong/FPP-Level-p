import ClassicalFPP.OrdinarySmoothCompactTransport
import ClassicalFPP.PositiveCompactHaarForm

/-! The mixed form on the actual ordinary Harish--Chandra modules. -/

noncomputable section

open CategoryTheory WithConv Representation MeasureTheory
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct

namespace ClassicalFPP.OrdinaryInduction

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {E H K C V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {IK : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K]
  [ChartedSpace H K] [LieGroup IK ∞ K] [BoundarylessManifold IK K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
  [Group C] [AddCommGroup V] [Module ℂ V]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀

/-- Transport the earlier mixed Haar form from the compact coefficient
realization to two ordinary modules. The same positive compact form on
the source supplies the normalization of the long operator. -/
theorem exists_ordinaryMixedPairing_of_compactHaar
    (X_neg X_pos : Representations.{u} P.pairCoordinates)
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (ev_neg : X_neg.V →ₗ[ℂ] V) (ev_pos : X_pos.V →ₗ[ℂ] V)
    (i : C →* K) (σ : Representation ℂ C V)
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : ∀ v ≠ 0, 0 < (b v v).re) :
    let T := smoothLocallyFinitePart IK (coind i σ)
    let π_neg := (pointRepresentation X_neg.coaction).comp κ
    let π_pos := (pointRepresentation X_pos.coaction).comp κ
    ∀ (e_neg : Representation.Equiv π_neg T.toRepresentation)
      (e_pos : Representation.Equiv π_pos T.toRepresentation)
      (he_neg : ∀ v k, (e_neg v).val.val k = ev_neg (π_neg k v))
      (he_pos : ∀ v k, (e_pos v).val.val k = ev_pos (π_pos k v))
      (H₀ : T.toSubmodule →ₗ⋆[ℂ] T.toSubmodule →ₗ[ℂ] ℂ),
      (∀ v w, H₀ v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) →
      H₀.IsSymm → (∀ k v w, H₀ (T.toRepresentation k v) (T.toRepresentation k w) = H₀ v w) →
      (∀ (Y : g₀) v w,
        H₀ (e_neg (X_neg.action (1 ⊗ₜ[ℝ] Y) v)) (e_pos w) +
          H₀ (e_neg v) (e_pos (X_pos.action (1 ⊗ₜ[ℝ] Y) w)) = 0) →
      ∃ (B : X_neg.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ) (H_pos : X_pos.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ),
        (∀ v w, B v w = ∫ k, b (ev_neg (π_neg k v)) (ev_pos (π_pos k w)) ∂μ) ∧
        B.SeparatingLeft ∧
        (∀ k v w, B (π_neg k v) (π_pos k w) = B v w) ∧
        (∀ (Y : g₀) v w,
          B (X_neg.action (1 ⊗ₜ[ℝ] Y) v) w + B v (X_pos.action (1 ⊗ₜ[ℝ] Y) w) = 0) ∧
        H_pos.IsSymm ∧ (∀ v ≠ 0, 0 < (H_pos v v).re) ∧
        (∀ k v w, H_pos (π_pos k v) (π_pos k w) = H_pos v w) ∧
        ∀ v w, B (e_neg.symm (e_pos v)) w = H_pos v w := by
  intro T π_neg π_pos e_neg e_pos he_neg he_pos H₀ hH hsym hK hLie
  let B := (H₀.comp e_neg.toLinearEquiv.toLinearMap).compl₂ e_pos.toLinearEquiv.toLinearMap
  let H_pos := (H₀.comp e_pos.toLinearEquiv.toLinearMap).compl₂ e_pos.toLinearEquiv.toLinearMap
  have hpos := NormalizedParabolic.compactHaarForm_positive i σ μ b hb H₀ hH
  have hk_neg (k : K) (v : X_neg.V) : e_neg (π_neg k v) = T.toRepresentation k (e_neg v) :=
    e_neg.toIntertwiningMap.isIntertwining _ _ k v
  have hk_pos (k : K) (v : X_pos.V) : e_pos (π_pos k v) = T.toRepresentation k (e_pos v) :=
    e_pos.toIntertwiningMap.isIntertwining _ _ k v
  refine ⟨B, H_pos, ?_, ?_, ?_, hLie, ⟨fun v w ↦ hsym.eq (e_pos v) (e_pos w)⟩, ?_, ?_, ?_⟩
  · intro v w
    change H₀ (e_neg v) (e_pos w) = _
    rw [hH]
    simp only [he_neg, he_pos]
  · intro v hv
    obtain ⟨w, hw⟩ := e_pos.surjective (e_neg v)
    change e_pos w = e_neg v at hw
    have hz := hv w
    change H₀ (e_neg v) (e_pos w) = 0 at hz
    rw [hw] at hz
    have hv₀ : e_neg v = 0 := by
      by_contra hne
      exact (ne_of_gt (hpos _ hne)) (congrArg Complex.re hz)
    exact e_neg.injective (hv₀.trans (map_zero e_neg.toLinearEquiv).symm)
  · intro k v w
    change H₀ (e_neg (π_neg k v)) (e_pos (π_pos k w)) = H₀ (e_neg v) (e_pos w)
    rw [hk_neg, hk_pos, hK]
  · intro v hv
    exact hpos (e_pos v) fun hz ↦ hv (e_pos.injective (hz.trans (map_zero e_pos.toLinearEquiv).symm))
  · intro k v w
    change H₀ (e_pos (π_pos k v)) (e_pos (π_pos k w)) = H₀ (e_pos v) (e_pos w)
    rw [hk_pos, hk_pos, hK]
  · intro v w
    change H₀ (e_neg (e_neg.symm (e_pos v))) (e_pos w) = H₀ (e_pos v) (e_pos w)
    rw [Representation.Equiv.apply_symm_apply]

end ClassicalFPP.OrdinaryInduction
