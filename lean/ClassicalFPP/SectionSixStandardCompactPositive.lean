import ClassicalFPP.SectionSixOriginalCompactRho

/-! A regular positive element and the original standard compact half-sum. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem compactRowCoordinateRoots_regular {I V : Type*} [LinearOrder I] [AddCommGroup V]
    (E : Type*) (η : V →+ ℝ) (v : I → V) (hpos : ∀ i, 0 < η (v i))
    (hanti : StrictAnti (fun i ↦ η (v i))) {ν : V} (hν : ν ∈ compactRowCoordinateRoots E v) :
    η ν ≠ 0 := by
  rcases hν with ⟨_, (⟨_, i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl⟩)⟩
  · exact (hpos i).ne'
  · simpa only [map_neg] using neg_ne_zero.mpr (hpos i).ne'
  · simpa only [map_sub] using sub_ne_zero.mpr (hanti.injective.ne hij)
  · simpa only [map_add] using (add_pos (hpos i) (hpos j)).ne'
  · simpa only [map_neg, map_add] using neg_ne_zero.mpr (add_pos (hpos i) (hpos j)).ne'

def signaturePositivePlaneCoordinate (a b : ℕ) : Fin a ⊕ Fin b → ℂ
  | .inl i => ((a - i.val : ℕ) : ℂ)
  | .inr k => ((b - k.val : ℕ) : ℂ)

theorem descendingNatCoordinate_pos {n : ℕ} (i : Fin n) :
    0 < (((n - i.val : ℕ) : ℂ)).re := by
  have hi : 0 < n - i.val := Nat.sub_pos_of_lt i.isLt
  exact_mod_cast hi

theorem descendingNatCoordinate_strictAnti (n : ℕ) :
    StrictAnti (fun i : Fin n ↦ (((n - i.val : ℕ) : ℂ)).re) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hn : n - j.val < n - i.val := by omega
  change (((n - j.val : ℕ) : ℂ)).re < (((n - i.val : ℕ) : ℂ)).re
  exact_mod_cast hn

variable {a b : ℕ} (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E (Fin a) F (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E (Fin a) F (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E (Fin a) F (Fin b))) (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan E (Fin a) F (Fin b))
  (hD : D.h = signatureStandardCompactCartan E (Fin a) F (Fin b) P)

def signatureChosenPositiveElement : D.h :=
  (signatureChosenCompactCartanEquiv E (Fin a) F (Fin b) P D hθ hD).symm
    (signaturePositivePlaneCoordinate a b)

theorem signatureChosenCompactWeight_on_positiveElement (p : Fin a ⊕ Fin b) :
    signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD p
      (signatureChosenPositiveElement E F P D hθ hD) = signaturePositivePlaneCoordinate a b p := by
  change (signatureChosenCompactCartanEquiv E (Fin a) F (Fin b) P D hθ hD
    ((signatureChosenCompactCartanEquiv E (Fin a) F (Fin b) P D hθ hD).symm
      (signaturePositivePlaneCoordinate a b))) p = _
  rw [LinearEquiv.apply_symm_apply]

theorem signatureChosenPositiveElement_first_pos (i : Fin a) :
    0 < (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inl i)
      (signatureChosenPositiveElement E F P D hθ hD)).re := by
  rw [signatureChosenCompactWeight_on_positiveElement]
  exact descendingNatCoordinate_pos i

theorem signatureChosenPositiveElement_second_pos (k : Fin b) :
    0 < (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inr k)
      (signatureChosenPositiveElement E F P D hθ hD)).re := by
  rw [signatureChosenCompactWeight_on_positiveElement]
  exact descendingNatCoordinate_pos k

theorem signatureChosenPositiveElement_first_strictAnti :
    StrictAnti (fun i : Fin a ↦ (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inl i)
      (signatureChosenPositiveElement E F P D hθ hD)).re) := by
  simpa only [signatureChosenCompactWeight_on_positiveElement, signaturePositivePlaneCoordinate] using
    descendingNatCoordinate_strictAnti a

theorem signatureChosenPositiveElement_second_strictAnti :
    StrictAnti (fun k : Fin b ↦ (signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inr k)
      (signatureChosenPositiveElement E F P D hθ hD)).re) := by
  simpa only [signatureChosenCompactWeight_on_positiveElement, signaturePositivePlaneCoordinate] using
    descendingNatCoordinate_strictAnti b

theorem signatureChosenPositiveElement_regular (α : D.h.root) :
    (α.val (signatureChosenPositiveElement E F P D hθ hD)).re ≠ 0 := by
  let η := cartanWeightRealEvaluation D.h (signatureChosenPositiveElement E F P D hθ hD)
  have hr : α.val.toLinear ∈
      compactRowCoordinateRoots E (fun i ↦ signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inl i)) ∪
        compactRowCoordinateRoots F (fun k ↦ signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inr k)) := by
    rw [← signature_chosen_compact_roots E (Fin a) F (Fin b) P D hθ hD]
    exact ⟨α, rfl⟩
  rcases hr with hr | hr
  · exact compactRowCoordinateRoots_regular E η _
      (signatureChosenPositiveElement_first_pos E F P D hθ hD)
      (signatureChosenPositiveElement_first_strictAnti E F P D hθ hD) hr
  · exact compactRowCoordinateRoots_regular F η _
      (signatureChosenPositiveElement_second_pos E F P D hθ hD)
      (signatureChosenPositiveElement_second_strictAnti E F P D hθ hD) hr

def signatureStandardPositiveWeightData : CompactWeightData P :=
  { D with
    positiveElement := signatureChosenPositiveElement E F P D hθ hD
    regular := signatureChosenPositiveElement_regular E F P D hθ hD }

theorem signature_standard_positive_compact_rho
    (hpos : D.positiveElement = signatureChosenPositiveElement E F P D hθ hD) :
    D.rho =
      (∑ i : Fin a, (((a - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0) •
        signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inl i)) +
      ∑ k : Fin b, (((b - (k.val + 1) : ℕ) : ℂ) + if Nonempty F then 1 / 2 else 0) •
        signatureChosenCompactWeight E (Fin a) F (Fin b) P D hθ hD (.inr k) := by
  apply signature_chosen_compact_rho_coordinates E F P D hθ hD
  · rw [hpos]
    exact signatureChosenPositiveElement_first_pos E F P D hθ hD
  · rw [hpos]
    exact signatureChosenPositiveElement_second_pos E F P D hθ hD
  · rw [hpos]
    exact signatureChosenPositiveElement_first_strictAnti E F P D hθ hD
  · rw [hpos]
    exact signatureChosenPositiveElement_second_strictAnti E F P D hθ hD

end ClassicalFPP.SectionSix
