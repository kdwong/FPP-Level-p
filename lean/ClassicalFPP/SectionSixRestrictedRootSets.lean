import ClassicalFPP.SectionSixOriginalRootCoordinates

/-! The exact restricted orthogonal root sets, including the odd-odd short roots. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Restriction
variable {E I J V W : Type*} [Subsingleton J] [AddCommGroup V] [AddCommGroup W]
  (A : V →+ W) (ef : I ⊕ J → V) (ec : I → W)
  (hp : ∀ i, A (ef (.inl i)) = ec i) (hz : ∀ z, A (ef (.inr z)) = 0)

include hp hz in
theorem restricted_orthogonal_root_mem {ν : V} (hν : ν ∈ compactRowCoordinateRoots E ef)
    (hne : A ν ≠ 0) : A ν ∈ compactRowCoordinateRoots (E ⊕ J) ec := by
  refine ⟨hne, ?_⟩
  rcases hν.2 with ⟨⟨z⟩, i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl⟩
  · rcases i with i | i
    · exact Or.inl ⟨⟨.inl z⟩, i, Or.inl (hp i)⟩
    · exact (hne (hz i)).elim
  · rcases i with i | i
    · exact Or.inl ⟨⟨.inl z⟩, i, Or.inr (by rw [map_neg, hp])⟩
    · exact (hne (by rw [map_neg, hz, neg_zero])).elim
  · rcases i with i | z <;> rcases j with j | w
    · exact Or.inr ⟨i, j, (fun he ↦ hij (congrArg Sum.inl he)), Or.inl (by rw [map_sub, hp, hp])⟩
    · exact Or.inl ⟨⟨.inr w⟩, i, Or.inl (by rw [map_sub, hp, hz, sub_zero])⟩
    · exact Or.inl ⟨⟨.inr z⟩, j, Or.inr (by rw [map_sub, hz, hp, zero_sub])⟩
    · exact (hij (congrArg Sum.inr (Subsingleton.elim z w))).elim
  · rcases i with i | z <;> rcases j with j | w
    · exact Or.inr ⟨i, j, (fun he ↦ hij (congrArg Sum.inl he)), Or.inr (Or.inl (by rw [map_add, hp, hp]))⟩
    · exact Or.inl ⟨⟨.inr w⟩, i, Or.inl (by rw [map_add, hp, hz, add_zero])⟩
    · exact Or.inl ⟨⟨.inr z⟩, j, Or.inl (by rw [map_add, hz, hp, zero_add])⟩
    · exact (hij (congrArg Sum.inr (Subsingleton.elim z w))).elim
  · rcases i with i | z <;> rcases j with j | w
    · exact Or.inr ⟨i, j, (fun he ↦ hij (congrArg Sum.inl he)), Or.inr (Or.inr (by rw [map_neg, map_add, hp, hp]))⟩
    · exact Or.inl ⟨⟨.inr w⟩, i, Or.inr (by rw [map_neg, map_add, hp, hz, add_zero])⟩
    · exact Or.inl ⟨⟨.inr z⟩, j, Or.inr (by rw [map_neg, map_add, hz, hp, zero_add])⟩
    · exact (hij (congrArg Sum.inr (Subsingleton.elim z w))).elim

include hp hz in
theorem restricted_orthogonal_root_surjective {ζ : W}
    (hζ : ζ ∈ compactRowCoordinateRoots (E ⊕ J) ec) :
    ∃ ν ∈ compactRowCoordinateRoots E ef, A ν = ζ := by
  have hpre (ν : V) (he : A ν = ζ)
      (hs : (Nonempty E ∧ ∃ i, ν = ef i ∨ ν = -ef i) ∨
        ∃ i j, i ≠ j ∧ (ν = ef i - ef j ∨ ν = ef i + ef j ∨ ν = -(ef i + ef j))) :
      ∃ ν ∈ compactRowCoordinateRoots E ef, A ν = ζ :=
    ⟨ν, ⟨(fun hn ↦ hζ.1 (he.symm.trans (by rw [hn, map_zero]))), hs⟩, he⟩
  rcases hζ.2 with ⟨⟨z | z⟩, i, he | he⟩ | ⟨i, j, hij, he | he | he⟩
  · exact hpre (ef (.inl i)) ((hp i).trans he.symm) (Or.inl ⟨⟨z⟩, .inl i, Or.inl rfl⟩)
  · exact hpre (-ef (.inl i)) (by rw [map_neg, hp, he]) (Or.inl ⟨⟨z⟩, .inl i, Or.inr rfl⟩)
  · exact hpre (ef (.inl i) - ef (.inr z)) (by rw [map_sub, hp, hz, sub_zero, he])
      (Or.inr ⟨.inl i, .inr z, (by intro h; cases h), Or.inl rfl⟩)
  · exact hpre (ef (.inr z) - ef (.inl i)) (by rw [map_sub, hz, hp, zero_sub, he])
      (Or.inr ⟨.inr z, .inl i, (by intro h; cases h), Or.inl rfl⟩)
  · exact hpre (ef (.inl i) - ef (.inl j)) (by rw [map_sub, hp, hp, he])
      (Or.inr ⟨.inl i, .inl j, (fun h ↦ hij (Sum.inl.inj h)), Or.inl rfl⟩)
  · exact hpre (ef (.inl i) + ef (.inl j)) (by rw [map_add, hp, hp, he])
      (Or.inr ⟨.inl i, .inl j, (fun h ↦ hij (Sum.inl.inj h)), Or.inr (Or.inl rfl)⟩)
  · exact hpre (-(ef (.inl i) + ef (.inl j))) (by rw [map_neg, map_add, hp, hp, he])
      (Or.inr ⟨.inl i, .inl j, (fun h ↦ hij (Sum.inl.inj h)), Or.inr (Or.inr rfl)⟩)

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

theorem signature_original_restricted_root_range (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    Set.range C.root = compactRowCoordinateRoots
      (Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ))
      (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) := by
  let ef := signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  let ec := signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
  let A := C.includeCompact.dualMap.toAddMonoidHom
  have hp := signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  have hz := signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  ext ζ
  constructor
  · rintro ⟨α, rfl⟩
    have hr : α.val.toLinear ∈ compactRowCoordinateRoots (Fin ((ε + δ) % 2)) ef := by
      rw [← signature_original_full_root_range P hθ D Q C hD hε hδ]
      exact Set.mem_range_self α
    exact restricted_orthogonal_root_mem A ef ec hp hz hr
      (signature_bottomLayer_root_nonzero (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD α)
  · intro hζ
    obtain ⟨ν, hν, he⟩ := restricted_orthogonal_root_surjective A ef ec hp hz hζ
    rw [← signature_original_full_root_range P hθ D Q C hD hε hδ] at hν
    obtain ⟨α, rfl⟩ := hν
    exact ⟨α, he⟩

end Signature
end ClassicalFPP.SectionSix
