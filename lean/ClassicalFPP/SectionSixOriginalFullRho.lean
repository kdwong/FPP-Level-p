import ClassicalFPP.SectionSixNonnegativePositiveRows
import ClassicalFPP.SectionSixSignedRootCoordinates

/-! The actual original full and restricted positive half-sums in every parity. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Cartan
variable {M I : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]

def cartanRootHalfSum (positive : h.root → Prop) : Module.Dual ℂ h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter positive, α.val.toLinear

variable [Fintype I] [DecidableEq I] (E : Type*) (e : Basis I ℂ (Module.Dual ℂ h)) (T : h)

theorem exists_ordered_cartan_halfSum
    (hroots : Set.range (fun α : h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E e)
    (hregular : ∀ α : h.root, (α.val T).re ≠ 0) :
    let η := cartanWeightRealEvaluation h T
    let b := nonnegativeHeightBasis e η
    ∃ f : Fin (Fintype.card I) ≃ I,
      (∀ i, 0 ≤ η (b (f i))) ∧ (Nonempty E → ∀ i, 0 < η (b (f i))) ∧
      StrictAnti (fun i ↦ η (b (f i))) ∧
      cartanRootHalfSum h (fun α ↦ 0 < (α.val T).re) =
        ∑ i : Fin (Fintype.card I),
          ((((Fintype.card I - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0)) • b (f i) := by
  let η := cartanWeightRealEvaluation h T
  have hreg : ∀ ν ∈ compactRowCoordinateRoots E e, η ν ≠ 0 := by
    intro ν hν
    rw [← hroots] at hν
    obtain ⟨α, rfl⟩ := hν
    exact hregular α
  obtain ⟨f, hn, hs, ha⟩ := exists_ordered_nonnegative_root_coordinates e η hreg
  refine ⟨f, hn, hs, ha, ?_⟩
  have hr : Set.range (fun α : h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots E (nonnegativeHeightBasis e η ∘ f) := by
    rw [compactRowCoordinateRoots_reindex f (nonnegativeHeightBasis e η), nonnegativeHeightBasis_roots]
    exact hroots
  exact complexOneRow_actual_halfSum h E (nonnegativeHeightBasis e η) f T hr hn hs ha f.injective

end Cartan

theorem nonnegative_typeD_halfSum_zero_coordinate {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (e : Basis I ℂ V) (η : V →+ ℝ)
    (f : Fin (Fintype.card I) ≃ I)
    (hn : ∀ i, 0 ≤ η (nonnegativeHeightBasis e η (f i)))
    (ha : StrictAnti (fun i ↦ η (nonnegativeHeightBasis e η (f i))))
    (j : I) (hj : η (e j) = 0) :
    e.repr (∑ i : Fin (Fintype.card I),
      (((Fintype.card I - (i.val + 1) : ℕ) : ℂ)) • nonnegativeHeightBasis e η (f i)) j = 0 := by
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, Finsupp.smul_apply]
  by_cases hij : f i = j
  · have hz : η (nonnegativeHeightBasis e η (f i)) = 0 := by
      rw [nonnegativeHeightBasis_height, hij, hj, abs_zero]
    have hlast : Fintype.card I - (i.val + 1) = 0 := by
      by_contra hh
      have hlt : i.val + 1 < Fintype.card I := by omega
      let k : Fin (Fintype.card I) := ⟨i.val + 1, hlt⟩
      have hik : i < k := by change i.val < i.val + 1; omega
      have hki := ha hik
      have hk := hn k
      change η (nonnegativeHeightBasis e η (f k)) < η (nonnegativeHeightBasis e η (f i)) at hki
      rw [hz] at hki
      linarith
    simp only [hlast, Nat.cast_zero, zero_smul]
  · have hb : e.repr (nonnegativeHeightBasis e η (f i)) j = 0 := by
      rw [nonnegativeHeightBasis_apply]
      split_ifs <;> simp [hij, Ne.symm hij]
    rw [hb, smul_zero]

section Restriction
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

theorem bottomLayer_rho_all_eq_full_restriction :
    C.rho (fun _ ↦ True) = (cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos).comp C.includeCompact := by
  ext T
  simp only [BottomLayerCartan.rho, cartanRootHalfSum, true_and,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, BottomLayerCartan.root]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

def OrderedFullRhoExpansion (E : Type*) (e : Basis I ℂ (Module.Dual ℂ Q.C.h)) : Prop :=
  let η := cartanWeightRealEvaluation Q.C.h (C.includeCompact C.positiveElement)
  let b := nonnegativeHeightBasis e η
  ∃ f : Fin (Fintype.card I) ≃ I,
    (∀ i, 0 ≤ η (b (f i))) ∧ (Nonempty E → ∀ i, 0 < η (b (f i))) ∧
    StrictAnti (fun i ↦ η (b (f i))) ∧
    cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos =
      (∑ i : Fin (Fintype.card I),
        ((((Fintype.card I - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0)) • b (f i)) ∧
    C.rho (fun _ ↦ True) =
      ∑ i : Fin (Fintype.card I),
        ((((Fintype.card I - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0)) •
          (b (f i)).comp C.includeCompact

theorem bottomLayer_ordered_full_rho (E : Type*) (e : Basis I ℂ (Module.Dual ℂ Q.C.h))
    (hroots : Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E e)
    (hregular : ∀ α : Q.C.h.root, (α.val (C.includeCompact C.positiveElement)).re ≠ 0)
    (hpositive : ∀ α : Q.C.h.root,
      Q.C.rootBase.IsPos α ↔ 0 < (α.val (C.includeCompact C.positiveElement)).re) :
    OrderedFullRhoExpansion C E e := by
  obtain ⟨f, hn, hs, ha, hf⟩ := exists_ordered_cartan_halfSum Q.C.h E e
    (C.includeCompact C.positiveElement) hroots hregular
  have hp : Q.C.rootBase.IsPos = fun α ↦ 0 < (α.val (C.includeCompact C.positiveElement)).re :=
    funext (fun α ↦ propext (hpositive α))
  refine ⟨f, hn, hs, ha, ?_, ?_⟩
  · rw [hp]
    exact hf
  · rw [bottomLayer_rho_all_eq_full_restriction, hp, hf]
    ext T
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]

theorem bottomLayer_full_rho_zero_coordinate (E : Type*) (e : Basis I ℂ (Module.Dual ℂ Q.C.h))
    (hexp : OrderedFullRhoExpansion C E e) (hshort : ¬ Nonempty E) (j : I)
    (hj : (e j (C.includeCompact C.positiveElement)).re = 0) :
    e.repr (cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos) j = 0 := by
  obtain ⟨f, hn, _, ha, hf, _⟩ := hexp
  simp only [if_neg hshort, add_zero] at hf
  rw [hf]
  exact nonnegative_typeD_halfSum_zero_coordinate e
    (cartanWeightRealEvaluation Q.C.h (C.includeCompact C.positiveElement)) f hn ha j hj

end Restriction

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

theorem signature_original_full_rho_coordinates (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    OrderedFullRhoExpansion C (Fin ((ε + δ) % 2))
      (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD) := by
  exact bottomLayer_ordered_full_rho C (Fin ((ε + δ) % 2))
    (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_original_full_root_range P hθ D Q C hD hε hδ)
    (signature_bottomLayer_compact_positiveElement_regular (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_bottomLayer_full_positive_iff (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)

theorem signature_original_full_rho_extra_zero (hε : ε ≤ 1) (hδ : δ ≤ 1) (z : Fin ε × Fin δ) :
    (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD).repr
      (cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos) (.inr z) = 0 := by
  have he : ε = 1 := by have hz := z.1.isLt; omega
  have hd : δ = 1 := by have hz := z.2.isLt; omega
  subst ε
  subst δ
  have hshort : ¬ Nonempty (Fin ((1 + 1) % 2)) := by
    change ¬ Nonempty (Fin 0)
    rintro ⟨v⟩
    exact Fin.elim0 v
  apply bottomLayer_full_rho_zero_coordinate C (Fin ((1 + 1) % 2))
    (signatureOriginalFullCartanDualBasis (Fin 1) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD)
    (signature_original_full_rho_coordinates P hθ D Q C hD hε hδ) hshort (.inr z)
  have hz := LinearMap.congr_fun
    (signature_full_dualBasis_restrict_unpaired (Fin 1) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD z)
    C.positiveElement
  change (signatureOriginalFullCartanDualBasis (Fin 1) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD
    (.inr z) (C.includeCompact C.positiveElement)).re = 0
  change signatureOriginalFullCartanDualBasis (Fin 1) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD
    (.inr z) (C.includeCompact C.positiveElement) = 0 at hz
  rw [hz]
  rfl

end Signature
end ClassicalFPP.SectionSix
