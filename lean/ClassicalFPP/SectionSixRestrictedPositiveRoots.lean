import ClassicalFPP.SectionSixRestrictedRootSets
import ClassicalFPP.SectionSixOriginalPositiveRoots

/-! Ordered positive restricted roots in the original compact-weight space. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem complex_positive_root_image_of_range {ι I V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] {n : ℕ} (E : Type*)
    (e : Basis I ℂ V) (f : Fin n → I) (η : V →+ ℝ)
    (root : ι → V) (positive : ι → Prop)
    (hroots : Set.range root = compactRowCoordinateRoots E (e ∘ f))
    (hpositive : ∀ α, positive α ↔ 0 < η (root α))
    (hn : ∀ i, 0 ≤ η (e (f i))) (hs : Nonempty E → ∀ i, 0 < η (e (f i)))
    (ha : StrictAnti (fun i ↦ η (e (f i)))) :
    (Finset.univ.filter positive).image root = complexPositiveRowRoots E e f := by
  ext ν
  rw [complexPositiveRowRoots_nonnegative_mem_iff E e f η hn hs ha ν]
  constructor
  · intro hν
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hν
    refine ⟨?_, (hpositive α).mp (Finset.mem_filter.mp hα).2⟩
    rw [← hroots]
    exact Set.mem_range_self α
  · rintro ⟨hr, hp⟩
    rw [← hroots] at hr
    obtain ⟨α, rfl⟩ := hr
    exact Finset.mem_image.mpr ⟨α,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpositive α).mpr hp⟩, rfl⟩

theorem ordered_positive_root_image_of_regular {ι I V : Type*} [Fintype ι]
    [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    (E : Type*) (e : Basis I ℂ V) (η : V →+ ℝ) (root : ι → V) (positive : ι → Prop)
    (hroots : Set.range root = compactRowCoordinateRoots E e)
    (hregular : ∀ α, η (root α) ≠ 0) (hpositive : ∀ α, positive α ↔ 0 < η (root α)) :
    let eb := nonnegativeHeightBasis e η
    ∃ f : Fin (Fintype.card I) ≃ I,
      (∀ i, 0 ≤ η (eb (f i))) ∧ (Nonempty E → ∀ i, 0 < η (eb (f i))) ∧
      StrictAnti (fun i ↦ η (eb (f i))) ∧
      (Finset.univ.filter positive).image root = complexPositiveRowRoots E eb f := by
  let eb := nonnegativeHeightBasis e η
  have hreg : ∀ ν ∈ compactRowCoordinateRoots E e, η ν ≠ 0 := by
    intro ν hν
    rw [← hroots] at hν
    obtain ⟨α, rfl⟩ := hν
    exact hregular α
  obtain ⟨f, hn, hs, ha⟩ := exists_ordered_nonnegative_root_coordinates e η hreg
  refine ⟨f, hn, hs, ha, ?_⟩
  have hrf : Set.range root = compactRowCoordinateRoots E (eb ∘ f) := by
    rw [compactRowCoordinateRoots_reindex f eb, nonnegativeHeightBasis_roots]
    exact hroots
  exact complex_positive_root_image_of_range E eb f η root positive hrf hpositive hn hs ha

section Signature
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

theorem signature_original_ordered_restricted_positive_roots (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    let I := Fin a ⊕ Fin b
    let E := Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)
    let e := signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    let b := nonnegativeHeightBasis e η
    ∃ f : Fin (Fintype.card I) ≃ I,
      (∀ i, 0 ≤ η (b (f i))) ∧ (Nonempty E → ∀ i, 0 < η (b (f i))) ∧
      StrictAnti (fun i ↦ η (b (f i))) ∧
      (Finset.univ.filter Q.C.rootBase.IsPos).image C.root = complexPositiveRowRoots E b f :=
  ordered_positive_root_image_of_regular
    (Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ))
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (cartanWeightRealEvaluation D.h C.positiveElement) C.root Q.C.rootBase.IsPos
    (signature_original_restricted_root_range P hθ D Q C hD hε hδ)
    (signature_bottomLayer_compact_positiveElement_regular (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_bottomLayer_full_positive_iff (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)

end Signature
end ClassicalFPP.SectionSix
