import ClassicalFPP.SectionSixOriginalCompactSites

/-! Compact diagonal separation and its full orthogonal centralizer. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

def lieFamilyCentralizer {ι L : Type*} [LieRing L] [LieAlgebra ℂ L] (A : ι → L) :
    LieSubalgebra ℂ L where
  carrier := {X | ∀ i, ⁅A i, X⁆ = 0}
  zero_mem' := fun i ↦ lie_zero (A i)
  add_mem' {X Y} hX hY := by
    intro i
    rw [lie_add, hX i, hY i, add_zero]
  smul_mem' z X hX := by
    intro i
    rw [lie_smul, hX i, smul_zero]
  lie_mem' {X Y} hX hY := by
    intro i
    rw [leibniz_lie, hX i, hY i, zero_lie, lie_zero, add_zero]

theorem lie_eq_zero_of_mem_abelian_subalgebra {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) [IsLieAbelian a] {X Y : L} (hX : X ∈ a) (hY : Y ∈ a) : ⁅X, Y⁆ = 0 :=
  congrArg Subtype.val (trivial_lie_zero a a ⟨X, hX⟩ ⟨Y, hY⟩)

theorem cartan_eq_familyCentralizer {ι L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] [IsLieAbelian a]
    (A : ι → L) (hA : ∀ i, A i ∈ a) (hZ : IsLieAbelian (lieFamilyCentralizer A)) :
    a = lieFamilyCentralizer A := by
  letI := hZ
  have ha : a ≤ lieFamilyCentralizer A := fun X hX i ↦
    lie_eq_zero_of_mem_abelian_subalgebra a (hA i) hX
  apply le_antisymm ha
  intro X hX
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := a)]
  apply (a.mem_normalizer_iff X).mpr
  intro Y hY
  rw [lie_eq_zero_of_mem_abelian_subalgebra (lieFamilyCentralizer A) hX (ha hY)]
  exact a.zero_mem

theorem lieFamilyCentralizer_isLieAbelian_of_map {ι L M : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    (F : L →ₗ⁅ℂ⁆ M) (hF : Function.Injective F) (A : ι → L) (B : ι → M)
    (hAB : ∀ i, F (A i) = B i) [IsLieAbelian (lieFamilyCentralizer B)] :
    IsLieAbelian (lieFamilyCentralizer A) := by
  have hmem {X : L} (hX : X ∈ lieFamilyCentralizer A) : F X ∈ lieFamilyCentralizer B := by
    intro i
    rw [← hAB, ← F.map_lie, hX i, map_zero]
  refine ⟨?_⟩
  intro X Y
  apply Subtype.ext
  apply hF
  change F ⁅X.val, Y.val⁆ = F (0 : L)
  rw [F.map_lie, map_zero]
  exact lie_eq_zero_of_mem_abelian_subalgebra (lieFamilyCentralizer B) (hmem X.property) (hmem Y.property)

theorem compactRowCartanWeight_zero {E I : Type*} (i : CompactRowIndex E I) :
    compactRowCartanWeight (0 : I → ℂ) i = 0 := by
  rcases i with i | i | i <;> simp [compactRowCartanWeight]

theorem compactRowCartanWeight_nonzero {E I : Type*} [Subsingleton E] [DecidableEq I]
    (i : CompactRowIndex E I) (hi : compactRowOpposite E I i ≠ i) :
    ∃ a : I → ℂ, compactRowCartanWeight a i ≠ 0 := by
  obtain ⟨a, ha⟩ := compactRowCartanWeight_separates i (compactRowOpposite E I i) (Ne.symm hi)
  refine ⟨a, ?_⟩
  intro hz
  exact ha (by rw [compactRowCartanWeight_opposite, hz, neg_zero])

theorem compactRows_cross_separate {E I F K : Type*} [Subsingleton E] [Subsingleton F]
    [DecidableEq I] [DecidableEq K] (i : CompactRowIndex E I) (j : CompactRowIndex F K)
    (hfix : ¬ (compactRowOpposite E I i = i ∧ compactRowOpposite F K j = j)) :
    ∃ a : I → ℂ, ∃ b : K → ℂ, compactRowCartanWeight a i ≠ compactRowCartanWeight b j := by
  by_cases hi : compactRowOpposite E I i = i
  · have hj : compactRowOpposite F K j ≠ j := fun hj ↦ hfix ⟨hi, hj⟩
    obtain ⟨b, hb⟩ := compactRowCartanWeight_nonzero j hj
    exact ⟨0, b, by rw [compactRowCartanWeight_zero]; exact Ne.symm hb⟩
  · obtain ⟨a, ha⟩ := compactRowCartanWeight_nonzero i hi
    exact ⟨a, 0, by rw [compactRowCartanWeight_zero]; exact ha⟩

theorem signatureCartanDiagonalCoordinate_separates_nonfixed {E I F K : Type*}
    [Subsingleton E] [Subsingleton F] [DecidableEq I] [DecidableEq K]
    (i j : OrthogonalCompactIndex E I F K) (hij : i ≠ j)
    (hfix : ¬ (orthogonalCompactOpposite E I F K i = i ∧ orthogonalCompactOpposite E I F K j = j)) :
    ∃ t : I ⊕ K → ℂ, signatureCartanDiagonalCoordinate t i ≠ signatureCartanDiagonalCoordinate t j := by
  rcases i with i | i <;> rcases j with j | j
  · exact signatureCartanDiagonalCoordinate_separates _ _ hij rfl
  · obtain ⟨a, b, hab⟩ := compactRows_cross_separate i j
      (fun h ↦ hfix ⟨congrArg Sum.inl h.1, congrArg Sum.inr h.2⟩)
    exact ⟨Sum.elim a b, hab⟩
  · obtain ⟨a, b, hab⟩ := compactRows_cross_separate i j
      (fun h ↦ hfix ⟨congrArg Sum.inr h.1, congrArg Sum.inl h.2⟩)
    exact ⟨Sum.elim b a, hab⟩
  · exact signatureCartanDiagonalCoordinate_separates _ _ hij rfl

def signatureUnpairedIndex {E I F K : Type*} : E ⊕ F → OrthogonalCompactIndex E I F K
  | .inl e => .inl (.inl e)
  | .inr f => .inr (.inl f)

theorem signature_fixed_iff_unpaired {E I F K : Type*} (i : OrthogonalCompactIndex E I F K) :
    orthogonalCompactOpposite E I F K i = i ↔ ∃ z : E ⊕ F, signatureUnpairedIndex z = i := by
  constructor
  · intro hi
    rcases i with (e | i | i) | (f | k | k)
    · exact ⟨.inl e, rfl⟩
    · simp [orthogonalCompactOpposite, compactRowOpposite] at hi
    · simp [orthogonalCompactOpposite, compactRowOpposite] at hi
    · exact ⟨.inr f, rfl⟩
    · simp [orthogonalCompactOpposite, compactRowOpposite] at hi
    · simp [orthogonalCompactOpposite, compactRowOpposite] at hi
  · rintro ⟨z, rfl⟩
    cases z <;> rfl

theorem sum_subsingleton_no_third {E F : Type*} [Subsingleton E] [Subsingleton F]
    (i j k : E ⊕ F) (hij : i ≠ j) : k = i ∨ k = j := by
  rcases i with i | i <;> rcases j with j | j
  · exact (hij (congrArg Sum.inl (Subsingleton.elim i j))).elim
  · cases k with
    | inl k => exact Or.inl (congrArg Sum.inl (Subsingleton.elim k i))
    | inr k => exact Or.inr (congrArg Sum.inr (Subsingleton.elim k j))
  · cases k with
    | inl k => exact Or.inr (congrArg Sum.inl (Subsingleton.elim k j))
    | inr k => exact Or.inl (congrArg Sum.inr (Subsingleton.elim k i))
  · exact (hij (congrArg Sum.inr (Subsingleton.elim i j))).elim

theorem signature_fixed_no_third {E I F K : Type*} [Subsingleton E] [Subsingleton F]
    (i j k : OrthogonalCompactIndex E I F K)
    (hi : orthogonalCompactOpposite E I F K i = i)
    (hj : orthogonalCompactOpposite E I F K j = j)
    (hk : orthogonalCompactOpposite E I F K k = k) (hij : i ≠ j) : k = i ∨ k = j := by
  obtain ⟨i', rfl⟩ := (signature_fixed_iff_unpaired i).mp hi
  obtain ⟨j', rfl⟩ := (signature_fixed_iff_unpaired j).mp hj
  obtain ⟨k', rfl⟩ := (signature_fixed_iff_unpaired k).mp hk
  have hne : i' ≠ j' := fun h ↦ hij (congrArg signatureUnpairedIndex h)
  rcases sum_subsingleton_no_third i' j' k' hne with he | he
  · exact Or.inl (congrArg signatureUnpairedIndex he)
  · exact Or.inr (congrArg signatureUnpairedIndex he)

section Matrices

variable {J ι : Type*} [Fintype J] [DecidableEq J] (opp : J → J) (ho : Function.Involutive opp)
  (d : ι → J → ℂ) (hd : ∀ t i, d t (opp i) = -d t i)

def pairedDiagonalFamilyCentralizer :
    LieSubalgebra ℂ (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)) :=
  lieFamilyCentralizer (fun t ↦ orthogonalPairingDiagonal opp ho (d t) (hd t))

theorem pairedDiagonalFamily_entry_zero
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hX : X ∈ pairedDiagonalFamilyCentralizer opp ho d hd) (i j : J)
    (hij : ∃ t, d t i ≠ d t j) : X.val i j = 0 := by
  obtain ⟨t, ht⟩ := hij
  have hz := congrArg (fun Y : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp) ↦ Y.val i j)
    (hX t)
  change ⁅Matrix.diagonal (d t), X.val⁆ i j = 0 at hz
  rw [matrixDiagonal_bracket_entry_complex] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

end Matrices
end ClassicalFPP.SectionSix
