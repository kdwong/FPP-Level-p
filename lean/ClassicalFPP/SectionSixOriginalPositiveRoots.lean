import ClassicalFPP.SectionSixOriginalFullRho

/-! The actual positive roots and half-sums in the same ordered signed coordinates. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Cartan
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)
  {I : Type*} [Fintype I] [DecidableEq I]
  (E : Type*) (e : Basis I ℂ (Module.Dual ℂ Q.C.h))

theorem bottomLayer_ordered_positive_root_finset
    (hroots : Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E e)
    (hexp : OrderedFullRhoExpansion C E e)
    (hpositive : ∀ α : Q.C.h.root,
      Q.C.rootBase.IsPos α ↔ 0 < (α.val (C.includeCompact C.positiveElement)).re) :
    let η := cartanWeightRealEvaluation Q.C.h (C.includeCompact C.positiveElement)
    let b := nonnegativeHeightBasis e η
    ∃ f : Fin (Fintype.card I) ≃ I,
      (∀ i, 0 ≤ η (b (f i))) ∧ (Nonempty E → ∀ i, 0 < η (b (f i))) ∧
      StrictAnti (fun i ↦ η (b (f i))) ∧
      ((Finset.univ.filter Q.C.rootBase.IsPos).image (fun α ↦ α.val.toLinear)) =
        complexPositiveRowRoots E b f ∧
      cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos =
        ∑ i : Fin (Fintype.card I),
          ((((Fintype.card I - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0)) • b (f i) ∧
      C.rho (fun _ ↦ True) =
        ∑ i : Fin (Fintype.card I),
          ((((Fintype.card I - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0)) •
            (b (f i)).comp C.includeCompact := by
  let η := cartanWeightRealEvaluation Q.C.h (C.includeCompact C.positiveElement)
  let b := nonnegativeHeightBasis e η
  obtain ⟨f, hn, hs, ha, hr, hc⟩ := hexp
  refine ⟨f, hn, hs, ha, ?_, hr, hc⟩
  have hp : Q.C.rootBase.IsPos = fun α ↦ 0 < (α.val (C.includeCompact C.positiveElement)).re :=
    funext (fun α ↦ propext (hpositive α))
  rw [hp]
  have hf : Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E (b ∘ f) := by
    rw [compactRowCoordinateRoots_reindex f b, nonnegativeHeightBasis_roots]
    exact hroots
  exact complexOneRow_positive_root_finset Q.C.h E b f (C.includeCompact C.positiveElement) hf hn hs ha

end Cartan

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

theorem signature_original_ordered_positive_roots (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    let I := (Fin a ⊕ Fin b) ⊕ (Fin ε × Fin δ)
    let e := signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
    let η := cartanWeightRealEvaluation Q.C.h (C.includeCompact C.positiveElement)
    let b := nonnegativeHeightBasis e η
    ∃ f : Fin (Fintype.card I) ≃ I,
      (∀ i, 0 ≤ η (b (f i))) ∧ (Nonempty (Fin ((ε + δ) % 2)) → ∀ i, 0 < η (b (f i))) ∧
      StrictAnti (fun i ↦ η (b (f i))) ∧
      ((Finset.univ.filter Q.C.rootBase.IsPos).image (fun α ↦ α.val.toLinear)) =
        complexPositiveRowRoots (Fin ((ε + δ) % 2)) b f ∧
      cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos =
        ∑ i : Fin (Fintype.card I),
          ((((Fintype.card I - (i.val + 1) : ℕ) : ℂ) +
            if Nonempty (Fin ((ε + δ) % 2)) then 1 / 2 else 0)) • b (f i) ∧
      C.rho (fun _ ↦ True) =
        ∑ i : Fin (Fintype.card I),
          ((((Fintype.card I - (i.val + 1) : ℕ) : ℂ) +
            if Nonempty (Fin ((ε + δ) % 2)) then 1 / 2 else 0)) •
            (b (f i)).comp C.includeCompact :=
  bottomLayer_ordered_positive_root_finset C (Fin ((ε + δ) % 2)) _
    (signature_original_full_root_range P hθ D Q C hD hε hδ)
    (signature_original_full_rho_coordinates P hθ D Q C hD hε hδ)
    (signature_bottomLayer_full_positive_iff (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)

end Signature
end ClassicalFPP.SectionSix
