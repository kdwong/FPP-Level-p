import ClassicalFPP.SectionSixStandardCompactRoots
import ClassicalFPP.SectionSixComplexPositiveRows

/-! Closed compact half-sums for the original orthogonal weight datum. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Cartan

variable {M : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]
  {a b : ℕ} (E F : Type*) (e : Basis (Fin a ⊕ Fin b) ℂ (Module.Dual ℂ h)) (T : h)

def cartanWeightRealEvaluation : Module.Dual ℂ h →+ ℝ where
  toFun ν := (ν T).re
  map_zero' := rfl
  map_add' _ _ := rfl

variable
  (hroots : Set.range (fun α : h.root ↦ α.val.toLinear) =
    compactRowCoordinateRoots E (fun i ↦ e (.inl i)) ∪
      compactRowCoordinateRoots F (fun k ↦ e (.inr k)))
  (hposI : ∀ i, 0 < (e (.inl i) T).re) (hposK : ∀ k, 0 < (e (.inr k) T).re)
  (hantiI : StrictAnti (fun i ↦ (e (.inl i) T).re))
  (hantiK : StrictAnti (fun k ↦ (e (.inr k) T).re))

include hroots hposI hposK hantiI hantiK in
theorem complexTwoRow_positive_root_finset :
    ((Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re)).image
      (fun α ↦ α.val.toLinear)) =
        complexPositiveRowRoots E e Sum.inl ∪ complexPositiveRowRoots F e Sum.inr := by
  let η := cartanWeightRealEvaluation h T
  have back {ν : Module.Dual ℂ h}
      (hr : ν ∈ compactRowCoordinateRoots E (fun i ↦ e (.inl i)) ∪
        compactRowCoordinateRoots F (fun k ↦ e (.inr k))) (hp : 0 < η ν) :
      ν ∈ (Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re)).image
        (fun α ↦ α.val.toLinear) := by
    rw [← hroots] at hr
    obtain ⟨α, hα⟩ := hr
    change (α.val.toLinear : Module.Dual ℂ h) = ν at hα
    refine Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hα⟩
    change 0 < ((α.val.toLinear : Module.Dual ℂ h) T).re
    rw [hα]
    exact hp
  ext ν
  rw [Finset.mem_union]
  constructor
  · intro hν
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hν
    have hp : 0 < η α.val.toLinear := (Finset.mem_filter.mp hα).2
    have hr : α.val.toLinear ∈ compactRowCoordinateRoots E (fun i ↦ e (.inl i)) ∪
        compactRowCoordinateRoots F (fun k ↦ e (.inr k)) := by
      rw [← hroots]
      exact ⟨α, rfl⟩
    rcases hr with hr | hr
    · exact Or.inl ((complexPositiveRowRoots_mem_iff E e Sum.inl η hposI hantiI _).mpr ⟨hr, hp⟩)
    · exact Or.inr ((complexPositiveRowRoots_mem_iff F e Sum.inr η hposK hantiK _).mpr ⟨hr, hp⟩)
  · rintro (hν | hν)
    · obtain ⟨hr, hp⟩ := (complexPositiveRowRoots_mem_iff E e Sum.inl η hposI hantiI ν).mp hν
      exact back (Or.inl hr) hp
    · obtain ⟨hr, hp⟩ := (complexPositiveRowRoots_mem_iff F e Sum.inr η hposK hantiK ν).mp hν
      exact back (Or.inr hr) hp

include hroots hposI hposK hantiI hantiK in
theorem complexTwoRow_actual_halfSum :
    (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re), α.val.toLinear =
      (∑ i : Fin a, (((a - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0) • e (.inl i)) +
        ∑ k : Fin b, (((b - (k.val + 1) : ℕ) : ℂ) + if Nonempty F then 1 / 2 else 0) • e (.inr k) := by
  let η := cartanWeightRealEvaluation h T
  have hd : Disjoint (complexPositiveRowRoots E e Sum.inl) (complexPositiveRowRoots F e Sum.inr) := by
    rw [Finset.disjoint_left]
    intro ν hI hK
    have hrI := ((complexPositiveRowRoots_mem_iff E e Sum.inl η hposI hantiI ν).mp hI).1
    have hrK := ((complexPositiveRowRoots_mem_iff F e Sum.inr η hposK hantiK ν).mp hK).1
    exact (Set.disjoint_left.mp (compactRowCoordinateRoots_disjoint_basis E F e)) hrI hrK
  have hs : (∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re), α.val.toLinear) =
      ∑ ν ∈ complexPositiveRowRoots E e Sum.inl ∪ complexPositiveRowRoots F e Sum.inr, ν := by
    rw [← complexTwoRow_positive_root_finset h E F e T hroots hposI hposK hantiI hantiK]
    rw [Finset.sum_image (fun α _ β _ he ↦ cartanRoot_toLinear_injective h he)]
  rw [hs, Finset.sum_union hd, smul_add,
    complexPositiveRowRoots_halfSum E e Sum.inl Sum.inl_injective,
    complexPositiveRowRoots_halfSum F e Sum.inr Sum.inr_injective]

end Cartan

variable {a b : ℕ} (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E (Fin a) F (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E (Fin a) F (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E (Fin a) F (Fin b))) (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan E (Fin a) F (Fin b))
  (hD : D.h = signatureStandardCompactCartan E (Fin a) F (Fin b) P)

theorem signature_chosen_compact_rho_coordinates
    (hposI : ∀ i, 0 < (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inl i)
      D.positiveElement).re)
    (hposK : ∀ k, 0 < (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inr k)
      D.positiveElement).re)
    (hantiI : StrictAnti (fun i ↦ (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inl i)
      D.positiveElement).re))
    (hantiK : StrictAnti (fun k ↦ (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inr k)
      D.positiveElement).re)) :
    D.rho =
      (∑ i : Fin a, (((a - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0) •
        signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inl i)) +
      ∑ k : Fin b, (((b - (k.val + 1) : ℕ) : ℂ) + if Nonempty F then 1 / 2 else 0) •
        signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inr k) := by
  let e := signatureChosenCompactDualBasis E (Fin a) F (Fin b) P D hθ hD
  have hr : Set.range (fun α : D.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots E (fun i ↦ e (.inl i)) ∪ compactRowCoordinateRoots F (fun k ↦ e (.inr k)) := by
    simpa only [e, signatureChosenCompactDualBasis_apply] using
      signature_chosen_compact_roots E (Fin a) F (Fin b) P D hθ hD
  have he := complexTwoRow_actual_halfSum D.h E F e D.positiveElement hr
    (by simpa only [e, signatureChosenCompactDualBasis_apply] using hposI)
    (by simpa only [e, signatureChosenCompactDualBasis_apply] using hposK)
    (by simpa only [e, signatureChosenCompactDualBasis_apply] using hantiI)
    (by simpa only [e, signatureChosenCompactDualBasis_apply] using hantiK)
  simpa only [CompactWeightData.rho, e, signatureChosenCompactDualBasis_apply] using he

end ClassicalFPP.SectionSix
