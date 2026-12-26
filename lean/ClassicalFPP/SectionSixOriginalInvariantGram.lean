import ClassicalFPP.SectionSixComplexInvariantGram

/-! Gram classification of the original positive compact-weight form in every parity. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem scalar_gram_of_equal_diagonal {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (e : Basis I ℂ V) (B : V → V → ℝ)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hdiag : ∀ i j, B (e i) (e i) = B (e j) (e j))
    (hoff : ∀ i j, i ≠ j → B (e i) (e j) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, B (e i) (e j) = if i = j then c else 0 := by
  by_cases hI : Nonempty I
  · let i₀ := hI.some
    refine ⟨B (e i₀) (e i₀), hpos _ (e.ne_zero _), ?_⟩
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact hdiag i i₀
    · rw [if_neg hij]
      exact hoff i j hij
  · refine ⟨1, by norm_num, ?_⟩
    intro i
    exact (hI ⟨i⟩).elim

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

theorem signature_full_invariantForm_diagonal_eq (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (p q : (Fin a ⊕ Fin b) ⊕ (Fin ε × Fin δ)) :
    C.form.form (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD p)
        (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD p) =
      C.form.form (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD q)
        (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD q) :=
  complex_orthogonal_invariantForm_diagonal_eq Q.C.rootSystem C.form (Fin ((ε + δ) % 2))
    (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_original_full_root_range P hθ D Q C hD hε hδ) p q

theorem signature_full_invariantForm_off_diagonal (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ)
    (p q : (Fin a ⊕ Fin b) ⊕ (Fin ε × Fin δ)) (hpq : p ≠ q) :
    C.form.form (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD p)
      (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD q) = 0 := by
  rcases hcase with hs | hn
  · have hE : Nonempty (Fin ((ε + δ) % 2)) := by
      rw [hs]
      exact ⟨0⟩
    exact complex_typeB_invariantForm_off_diagonal Q.C.rootSystem C.form (Fin ((ε + δ) % 2))
      (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
      (signature_original_full_root_range P hθ D Q C hD hε hδ) hE p q hpq
  · have hn' : 3 ≤ Fintype.card ((Fin a ⊕ Fin b) ⊕ (Fin ε × Fin δ)) := by
      simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hn
    exact complex_orthogonal_invariantForm_off_diagonal Q.C.rootSystem C.form (Fin ((ε + δ) % 2))
      (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
      (signature_original_full_root_range P hθ D Q C hD hε hδ) hn' p q hpq

include C in
theorem signature_compact_weightForm_diagonal_eq (hε : ε ≤ 1) (hδ : δ ≤ 1) (p q : Fin a ⊕ Fin b) :
    D.weightForm (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD p)
        (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD p) =
      D.weightForm (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD q)
        (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD q) := by
  exact (signature_weightForm_compact_basis_agrees (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD p p).trans
    ((congrArg Complex.re (signature_full_invariantForm_diagonal_eq P hθ D Q C hD hε hδ (.inl p) (.inl q))).trans
      (signature_weightForm_compact_basis_agrees (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD q q).symm)

include C in
theorem signature_compact_weightForm_off_diagonal (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ) (p q : Fin a ⊕ Fin b) (hpq : p ≠ q) :
    D.weightForm (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD p)
      (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD q) = 0 := by
  exact (signature_weightForm_compact_basis_agrees (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD p q).trans
    (congrArg Complex.re (signature_full_invariantForm_off_diagonal P hθ D Q C hD hε hδ hcase
      (.inl p) (.inl q) (fun he ↦ hpq (Sum.inl.inj he))))

include C in
theorem signature_compact_weightForm_scalar_gram (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ ∨ a + b ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : Fin a ⊕ Fin b,
      D.weightForm (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD p)
        (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD q) =
          if p = q then c else 0 := by
  apply scalar_gram_of_equal_diagonal
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (fun x y ↦ D.weightForm x y) D.positive
    (signature_compact_weightForm_diagonal_eq P hθ D Q C hD hε hδ)
  intro p q hpq
  rcases hcase with hs | hn | hsmall
  · exact signature_compact_weightForm_off_diagonal P hθ D Q C hD hε hδ (Or.inl hs) p q hpq
  · exact signature_compact_weightForm_off_diagonal P hθ D Q C hD hε hδ (Or.inr hn) p q hpq
  · have hc : Fintype.card (Fin a ⊕ Fin b) ≤ 1 := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using hsmall
    haveI : Subsingleton (Fin a ⊕ Fin b) := Fintype.card_le_one_iff_subsingleton.mp hc
    exact (hpq (Subsingleton.elim p q)).elim

include C in
theorem signature_compact_weightForm_gram_classification (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    (ε = 0 ∧ δ = 0 ∧ a + b = 2) ∨
      ∃ c : ℝ, 0 < c ∧ ∀ p q : Fin a ⊕ Fin b,
        D.weightForm (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD p)
          (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD q) =
            if p = q then c else 0 := by
  by_cases hex : ε = 0 ∧ δ = 0 ∧ a + b = 2
  · exact Or.inl hex
  apply Or.inr
  apply signature_compact_weightForm_scalar_gram P hθ D Q C hD hε hδ
  have he : ε = 0 ∨ ε = 1 := by omega
  have hd : δ = 0 ∨ δ = 1 := by omega
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl
  · by_cases hs : a + b ≤ 1
    · exact Or.inr (Or.inr hs)
    · have hne : a + b ≠ 2 := by
        intro h
        exact hex ⟨rfl, rfl, h⟩
      exact Or.inr (Or.inl (by omega))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · by_cases hs : a + b ≤ 1
    · exact Or.inr (Or.inr hs)
    · exact Or.inr (Or.inl (by omega))

end ClassicalFPP.SectionSix
