import ClassicalFPP.SectionSixCompactOrderRho

/-! The original multiplicity-weighted half-sum in any compatible compact order. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem signature_full_short_extra_disjoint {ε δ : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    Nonempty (Fin ((ε + δ) % 2)) → ¬ Nonempty (Fin ε × Fin δ) := by
  rintro ⟨i⟩ ⟨j, k⟩
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have he : ε = 1 := by omega
  have hd : δ = 1 := by omega
  simp [he, hd] at hi

theorem signature_parity_halfSum_shift {ε δ : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    (Fintype.card (Fin ε × Fin δ) : ℂ) +
      (if Nonempty (Fin ((ε + δ) % 2)) then (1 / 2 : ℂ) else 0) = ((ε + δ : ℕ) : ℂ) / 2 := by
  have he : ε = 0 ∨ ε = 1 := by omega
  have hd : δ = 0 ∨ δ = 1 := by omega
  have h0 : ¬ Nonempty (Fin 0) := fun ⟨i⟩ ↦ Fin.elim0 i
  have h1 : Nonempty (Fin 1) := ⟨0⟩
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num [h0, h1]

section Cartan
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Subsingleton J]

theorem bottomLayer_rho_in_compact_order (E : Type*)
    (ef : Basis (I ⊕ J) ℂ (Module.Dual ℂ Q.C.h)) (ec : Basis I ℂ C.Weight)
    (hp : ∀ i, C.includeCompact.dualMap (ef (.inl i)) = ec i)
    (hz : ∀ j, C.includeCompact.dualMap (ef (.inr j)) = 0)
    (hroots : Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E ef)
    (hpositive : ∀ α, Q.C.rootBase.IsPos α ↔ 0 < (α.val (C.includeCompact C.positiveElement)).re)
    (hdisjoint : Nonempty E → ¬ Nonempty J) {n : ℕ} :
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    let bc := nonnegativeHeightBasis ec η
    ∀ f : Fin n ≃ I,
      (∀ i, 0 ≤ η (bc (f i))) → (Nonempty E → ∀ i, 0 < η (bc (f i))) →
      (Nonempty J → ∀ i, 0 < η (bc (f i))) → StrictAnti (fun i ↦ η (bc (f i))) →
      C.rho (fun _ ↦ True) =
        ∑ i : Fin n,
          ((((n - (i.val + 1) : ℕ) : ℂ) + (Fintype.card J : ℂ) +
            if Nonempty E then 1 / 2 else 0)) • bc (f i) := by
  intro η bc f hn hs hj ha
  rw [bottomLayer_rho_all_eq_full_restriction]
  exact full_halfSum_restrict_compact_order Q.C.h E ef ec C.includeCompact.dualMap
    (C.includeCompact C.positiveElement) η Q.C.rootBase.IsPos hp hz
    (fun _ ↦ rfl) hroots hpositive hdisjoint f hn hs hj ha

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

theorem signature_original_rho_in_compact_order (hε : ε ≤ 1) (hδ : δ ≤ 1) {n : ℕ} :
    let e := signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    let bc := nonnegativeHeightBasis e η
    ∀ f : Fin n ≃ Fin a ⊕ Fin b,
      (∀ i, 0 ≤ η (bc (f i))) →
      (Nonempty (Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)) → ∀ i, 0 < η (bc (f i))) →
      StrictAnti (fun i ↦ η (bc (f i))) →
      C.rho (fun _ ↦ True) =
        ∑ i : Fin n,
          ((((n - (i.val + 1) : ℕ) : ℂ) + ((ε + δ : ℕ) : ℂ) / 2)) • bc (f i) := by
  intro e η bc f hn hs ha
  have hc := bottomLayer_rho_in_compact_order C (Fin ((ε + δ) % 2))
    (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD) e
    (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_original_full_root_range P hθ D Q C hD hε hδ)
    (signature_bottomLayer_full_positive_iff (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_full_short_extra_disjoint hε hδ) f hn
    (fun ⟨z⟩ ↦ hs ⟨.inl z⟩) (fun ⟨z⟩ ↦ hs ⟨.inr z⟩) ha
  simpa only [add_assoc, signature_parity_halfSum_shift hε hδ] using hc

end Signature
end ClassicalFPP.SectionSix
