import ClassicalFPP.SectionSixOriginalFullCartan

/-! Plane and unpaired coordinates on the full orthogonal Cartan centralizer. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

def signatureUnpairedCrossMatrix {E I F K : Type*} (u : E × F → ℂ) :
    Matrix (OrthogonalCompactIndex E I F K) (OrthogonalCompactIndex E I F K) ℂ
  | .inl (.inl e), .inr (.inl f) => u (e, f)
  | .inr (.inl f), .inl (.inl e) => -u (e, f)
  | _, _ => 0

def signatureUnpairedCoordinates (E I F K : Type*) :
    Matrix (OrthogonalCompactIndex E I F K) (OrthogonalCompactIndex E I F K) ℂ →ₗ[ℂ] (E × F → ℂ) where
  toFun X p := X (.inl (.inl p.1)) (.inr (.inl p.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem signatureUnpairedCross_mem (u : E × F → ℂ) :
    signatureUnpairedCrossMatrix u ∈
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) := by
  rw [mem_orthogonalPairingLieAlgebra_iff _ (orthogonalCompactOpposite_involutive E I F K)]
  intro i j
  rcases i with (e | i | i) | (f | k | k) <;> rcases j with (e' | i' | i') | (f' | k' | k') <;>
    simp [signatureUnpairedCrossMatrix, orthogonalCompactOpposite, compactRowOpposite]

def signatureUnpairedCross (u : E × F → ℂ) :
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) :=
  ⟨signatureUnpairedCrossMatrix u, signatureUnpairedCross_mem E I F K u⟩

def signatureUnpairedCrossMap : (E × F → ℂ) →ₗ[ℂ]
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) where
  toFun := signatureUnpairedCross E I F K
  map_add' a b := by
    apply Subtype.ext
    ext i j
    rcases i with (e | i | i) | (f | k | k) <;> rcases j with (e' | i' | i') | (f' | k' | k') <;>
      simp [signatureUnpairedCross, signatureUnpairedCrossMatrix, add_comm]
  map_smul' z a := by
    apply Subtype.ext
    ext i j
    rcases i with (e | i | i) | (f | k | k) <;> rcases j with (e' | i' | i') | (f' | k' | k') <;>
      simp [signatureUnpairedCross, signatureUnpairedCrossMatrix, smul_eq_mul]

theorem signaturePairedDiagonal_mem_compactCentralizer (t : I ⊕ K → ℂ) :
    signaturePairedDiagonal E I F K t ∈ signaturePairedCompactCentralizer E I F K := by
  intro s
  apply Subtype.ext
  change Matrix.diagonal (signatureCartanDiagonalCoordinate s) * Matrix.diagonal (signatureCartanDiagonalCoordinate t) -
    Matrix.diagonal (signatureCartanDiagonalCoordinate t) * Matrix.diagonal (signatureCartanDiagonalCoordinate s) = 0
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm, sub_self]

theorem signatureUnpairedCross_mem_compactCentralizer (u : E × F → ℂ) :
    signatureUnpairedCross E I F K u ∈ signaturePairedCompactCentralizer E I F K := by
  intro t
  apply Subtype.ext
  change ⁅Matrix.diagonal (signatureCartanDiagonalCoordinate t), signatureUnpairedCrossMatrix u⁆ = 0
  ext i j
  rw [matrixDiagonal_bracket_entry_complex]
  rcases i with (e | i | i) | (f | k | k) <;> rcases j with (e' | i' | i') | (f' | k' | k') <;>
    simp [signatureUnpairedCrossMatrix, signatureCartanDiagonalCoordinate,
      signatureCartanWeight, compactRowCartanWeight]

theorem signaturePlaneCoordinates_cross (u : E × F → ℂ) :
    signaturePlaneCoordinates E I F K (signatureUnpairedCrossMatrix u) = 0 := by
  ext p
  cases p <;> rfl

theorem signatureUnpairedCoordinates_cross (u : E × F → ℂ) :
    signatureUnpairedCoordinates E I F K (signatureUnpairedCrossMatrix u) = u := by
  ext p
  cases p
  rfl

theorem signatureUnpairedCoordinates_diagonal (t : I ⊕ K → ℂ) :
    signatureUnpairedCoordinates E I F K (Matrix.diagonal (signatureCartanDiagonalCoordinate t)) = 0 := by
  ext p
  change Matrix.diagonal (signatureCartanDiagonalCoordinate t) (.inl (.inl p.1)) (.inr (.inl p.2)) = 0
  exact Matrix.diagonal_apply_ne _ (by simp)

theorem signaturePlaneCoordinates_diagonal_diag
    (X : Matrix (OrthogonalCompactIndex E I F K) (OrthogonalCompactIndex E I F K) ℂ) :
    signaturePlaneCoordinates E I F K (Matrix.diagonal X.diag) = signaturePlaneCoordinates E I F K X := by
  ext p
  change Matrix.diagonal X.diag (signaturePlaneIndex p) (signaturePlaneIndex p) = _
  rw [Matrix.diagonal_apply_eq]
  rfl

theorem signatureUnpairedCrossMatrix_diag_zero (u : E × F → ℂ) :
    (signatureUnpairedCrossMatrix (I := I) (K := K) u).diag = 0 := by
  ext i
  rcases i with (e | i | i) | (f | k | k) <;> rfl

theorem signaturePaired_diagonal_coordinates
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K))) :
    Matrix.diagonal X.val.diag =
      Matrix.diagonal (signatureCartanDiagonalCoordinate (signaturePlaneCoordinates E I F K X.val)) := by
  let Y := orthogonalPairingDiagonal (orthogonalCompactOpposite E I F K)
    (orthogonalCompactOpposite_involutive E I F K) (fun i ↦ X.val i i)
      (fun i ↦ (mem_orthogonalPairingLieAlgebra_iff _
        (orthogonalCompactOpposite_involutive E I F K) X.val).mp X.property i i)
  have he := signaturePairedDiagonal_reconstruct E I F K Y (Matrix.isDiag_diagonal _)
  change Matrix.diagonal X.val.diag = Matrix.diagonal (signatureCartanDiagonalCoordinate
    (signaturePlaneCoordinates E I F K (Matrix.diagonal X.val.diag))) at he
  rwa [signaturePlaneCoordinates_diagonal_diag] at he

theorem signatureUnpairedCrossMatrix_zero_nonfixed (u : E × F → ℂ)
    (i j : OrthogonalCompactIndex E I F K)
    (hfix : ¬ (orthogonalCompactOpposite E I F K i = i ∧ orthogonalCompactOpposite E I F K j = j)) :
    signatureUnpairedCrossMatrix u i j = 0 := by
  rcases i with (e | i | i) | (f | k | k) <;> rcases j with (e' | i' | i') | (f' | k' | k')
  all_goals first | rfl | exact (hfix ⟨rfl, rfl⟩).elim

theorem signaturePairedCompactCentralizer_reconstruct [Subsingleton E] [Subsingleton F]
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)))
    (hX : X ∈ signaturePairedCompactCentralizer E I F K) :
    X.val = Matrix.diagonal (signatureCartanDiagonalCoordinate (signaturePlaneCoordinates E I F K X.val)) +
      signatureUnpairedCrossMatrix (signatureUnpairedCoordinates E I F K X.val) := by
  rw [← signaturePaired_diagonal_coordinates E I F K X]
  ext i j
  rw [Matrix.add_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    have hz := congrFun (signatureUnpairedCrossMatrix_diag_zero E I F K (signatureUnpairedCoordinates E I F K X.val)) i
    change X.val i i = X.val i i + _
    change signatureUnpairedCrossMatrix (signatureUnpairedCoordinates E I F K X.val) i i = 0 at hz
    rw [hz, add_zero]
  · rw [Matrix.diagonal_apply_ne _ hij, zero_add]
    by_cases hfix : orthogonalCompactOpposite E I F K i = i ∧ orthogonalCompactOpposite E I F K j = j
    · obtain ⟨i', rfl⟩ := (signature_fixed_iff_unpaired i).mp hfix.1
      obtain ⟨j', rfl⟩ := (signature_fixed_iff_unpaired j).mp hfix.2
      rcases i' with e | f <;> rcases j' with e' | f'
      · exact (hij (congrArg (fun x ↦ Sum.inl (Sum.inl x)) (Subsingleton.elim e e'))).elim
      · rfl
      · exact (mem_orthogonalPairingLieAlgebra_iff _ (orthogonalCompactOpposite_involutive E I F K)
          X.val).mp X.property (.inl (.inl e')) (.inr (.inl f))
      · exact (hij (congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Subsingleton.elim f f'))).elim
    · rw [signaturePairedCompactCentralizer_entry_zero E I F K X hX i j hij hfix,
        signatureUnpairedCrossMatrix_zero_nonfixed E I F K _ i j hfix]

def signaturePairedFullCoordinateMap : signaturePairedCompactCentralizer E I F K →ₗ[ℂ]
    ((I ⊕ K → ℂ) × (E × F → ℂ)) where
  toFun X := (signaturePlaneCoordinates E I F K X.val.val, signatureUnpairedCoordinates E I F K X.val.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem signaturePairedFullCoordinateMap_injective [Subsingleton E] [Subsingleton F] :
    Function.Injective (signaturePairedFullCoordinateMap E I F K) := by
  intro X Y he
  have hp := congrArg Prod.fst he
  have hu := congrArg Prod.snd he
  change signaturePlaneCoordinates E I F K X.val.val = signaturePlaneCoordinates E I F K Y.val.val at hp
  change signatureUnpairedCoordinates E I F K X.val.val = signatureUnpairedCoordinates E I F K Y.val.val at hu
  apply Subtype.ext
  apply Subtype.ext
  rw [signaturePairedCompactCentralizer_reconstruct E I F K X.val X.property,
    signaturePairedCompactCentralizer_reconstruct E I F K Y.val Y.property, hp, hu]

theorem signaturePairedFullCoordinateMap_surjective :
    Function.Surjective (signaturePairedFullCoordinateMap E I F K) := by
  rintro ⟨t, u⟩
  let X := signaturePairedDiagonal E I F K t + signatureUnpairedCross E I F K u
  have hX : X ∈ signaturePairedCompactCentralizer E I F K :=
    (signaturePairedCompactCentralizer E I F K).add_mem
      (signaturePairedDiagonal_mem_compactCentralizer E I F K t) (signatureUnpairedCross_mem_compactCentralizer E I F K u)
  refine ⟨⟨X, hX⟩, ?_⟩
  apply Prod.ext
  · change signaturePlaneCoordinates E I F K
      (Matrix.diagonal (signatureCartanDiagonalCoordinate t) + signatureUnpairedCrossMatrix u) = t
    rw [map_add, signaturePlaneCoordinates_diagonal, signaturePlaneCoordinates_cross, add_zero]
  · change signatureUnpairedCoordinates E I F K
      (Matrix.diagonal (signatureCartanDiagonalCoordinate t) + signatureUnpairedCrossMatrix u) = u
    rw [map_add, signatureUnpairedCoordinates_diagonal, signatureUnpairedCoordinates_cross, zero_add]

def signaturePairedFullCoordinateEquiv [Subsingleton E] [Subsingleton F] :
    signaturePairedCompactCentralizer E I F K ≃ₗ[ℂ] ((I ⊕ K → ℂ) × (E × F → ℂ)) :=
  LinearEquiv.ofBijective (signaturePairedFullCoordinateMap E I F K)
    ⟨signaturePairedFullCoordinateMap_injective E I F K, signaturePairedFullCoordinateMap_surjective E I F K⟩

end ClassicalFPP.SectionSix
