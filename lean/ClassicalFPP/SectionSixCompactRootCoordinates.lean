import ClassicalFPP.SectionSixCompactRho

/-! The compact roots on the two original orthogonal rows. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def compactRowCartanWeight {E I V : Type*} [AddCommGroup V] (e : I → V) :
    CompactRowIndex E I → V :=
  Sum.elim (fun _ ↦ 0) (Sum.elim e (fun i ↦ -e i))

/-- The nonzero signed coordinate roots of one compact orthogonal row. -/
def compactRowCoordinateRoots (E : Type*) {I V : Type*} [AddCommGroup V] (e : I → V) : Set V :=
  {ν | ν ≠ 0 ∧ ((Nonempty E ∧ ∃ i, ν = e i ∨ ν = -e i) ∨
    ∃ i j, i ≠ j ∧ (ν = e i - e j ∨ ν = e i + e j ∨ ν = -(e i + e j)))}

theorem compactRow_matrix_root_differences {E I V : Type*} [AddCommGroup V] (e : I → V) :
    {ν | ∃ i j : CompactRowIndex E I, i ≠ compactRowOpposite E I j ∧ ν ≠ 0 ∧
      ν = compactRowCartanWeight e i - compactRowCartanWeight e j} =
        compactRowCoordinateRoots E e := by
  ext ν
  constructor
  · rintro ⟨i, j, hop, hν, he⟩
    refine ⟨hν, ?_⟩
    rcases i with i | i | i <;> rcases j with j | j | j
    · exact (hν (by simpa [compactRowCartanWeight] using he)).elim
    · exact Or.inl ⟨⟨i⟩, j, Or.inr (by simpa [compactRowCartanWeight] using he)⟩
    · exact Or.inl ⟨⟨i⟩, j, Or.inl (by simpa [compactRowCartanWeight] using he)⟩
    · exact Or.inl ⟨⟨j⟩, i, Or.inl (by simpa [compactRowCartanWeight] using he)⟩
    · have hij : i ≠ j := by
        rintro rfl
        exact hν (by simpa [compactRowCartanWeight] using he)
      exact Or.inr ⟨i, j, hij, Or.inl (by simpa [compactRowCartanWeight] using he)⟩
    · have hij : i ≠ j := by
        rintro rfl
        exact hop rfl
      exact Or.inr ⟨i, j, hij, Or.inr (Or.inl (by simpa [compactRowCartanWeight] using he))⟩
    · exact Or.inl ⟨⟨j⟩, i, Or.inr (by simpa [compactRowCartanWeight] using he)⟩
    · have hij : i ≠ j := by
        rintro rfl
        exact hop rfl
      exact Or.inr ⟨i, j, hij, Or.inr (Or.inr (by
        simpa [compactRowCartanWeight, sub_eq_add_neg, add_comm] using he))⟩
    · have hij : j ≠ i := by
        rintro rfl
        exact hν (by simpa [compactRowCartanWeight] using he)
      exact Or.inr ⟨j, i, hij, Or.inl (by
        simpa [compactRowCartanWeight, sub_eq_add_neg, add_comm] using he)⟩
  · rintro ⟨hν, (⟨⟨a⟩, i, he | he⟩ | ⟨i, j, hij, he | he | he⟩)⟩
    · exact ⟨.inr (.inl i), .inl a, by simp [compactRowOpposite], hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inl a, .inr (.inl i), by simp [compactRowOpposite], hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inr (.inl i), .inr (.inl j), by simp [compactRowOpposite], hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inr (.inl i), .inr (.inr j), by simpa [compactRowOpposite] using hij, hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inr (.inr i), .inr (.inl j), by simpa [compactRowOpposite] using hij, hν,
        by simpa [compactRowCartanWeight, sub_eq_add_neg, add_comm] using he⟩

theorem compactRowCoordinateRoots_empty {E I V : Type*} [AddCommGroup V]
    [IsEmpty E] [Subsingleton I] (e : I → V) : compactRowCoordinateRoots E e = ∅ := by
  ext ν
  simp only [compactRowCoordinateRoots, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, (⟨hE, _⟩ | ⟨i, j, hij, _⟩)⟩
  · exact not_nonempty_iff.mpr inferInstance hE
  · exact hij (Subsingleton.elim i j)

def signatureCartanWeight {E I F K V : Type*} [AddCommGroup V] (e : I → V) (f : K → V) :
    OrthogonalCompactIndex E I F K → V :=
  Sum.elim (compactRowCartanWeight e) (compactRowCartanWeight f)

theorem signature_matrix_root_differences {E I F K V : Type*} [AddCommGroup V]
    (e : I → V) (f : K → V) :
    {ν | ∃ i j : OrthogonalCompactIndex E I F K,
      orthogonalRowColor E I F K i = orthogonalRowColor E I F K j ∧
        i ≠ orthogonalCompactOpposite E I F K j ∧ ν ≠ 0 ∧
          ν = signatureCartanWeight e f i - signatureCartanWeight e f j} =
      compactRowCoordinateRoots E e ∪ compactRowCoordinateRoots F f := by
  ext ν
  constructor
  · rintro ⟨i, j, hc, hop, hν, he⟩
    rcases i with i | i <;> rcases j with j | j
    · apply Or.inl
      rw [← compactRow_matrix_root_differences e]
      exact ⟨i, j, fun h ↦ hop (congrArg Sum.inl h), hν, he⟩
    · exact Bool.noConfusion hc
    · exact Bool.noConfusion hc
    · apply Or.inr
      rw [← compactRow_matrix_root_differences f]
      exact ⟨i, j, fun h ↦ hop (congrArg Sum.inr h), hν, he⟩
  · rintro (hν | hν)
    · rw [← compactRow_matrix_root_differences e] at hν
      obtain ⟨i, j, hop, hν, he⟩ := hν
      exact ⟨.inl i, .inl j, rfl, fun h ↦ hop (Sum.inl.inj h), hν, he⟩
    · rw [← compactRow_matrix_root_differences f] at hν
      obtain ⟨i, j, hop, hν, he⟩ := hν
      exact ⟨.inr i, .inr j, rfl, fun h ↦ hop (Sum.inr.inj h), hν, he⟩

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)

theorem signature_compact_roots_eq_row_roots
    (hθ : P.theta = signatureRealCartan E I F K)
    (e : I → Module.Dual ℂ D.h) (f : K → Module.Dual ℂ D.h)
    (hdiag : ∀ T : D.h, (signatureCompactLieHom E I F K P T.val).val =
      Matrix.diagonal (fun i ↦ signatureCartanWeight e f i T)) :
    Set.range (fun α : D.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots E e ∪ compactRowCoordinateRoots F f := by
  rw [signature_compact_root_range E I F K P D hθ (signatureCartanWeight e f) hdiag]
  exact signature_matrix_root_differences e f

end ClassicalFPP.SectionSix
