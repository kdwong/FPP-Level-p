import ClassicalFPP.SectionSixCompactRootCoordinates

/-! Actual diagonal compact elements and their separating plane coordinates. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem compactRowCartanWeight_opposite {E I : Type*} (a : I → ℂ)
    (i : CompactRowIndex E I) :
    compactRowCartanWeight a (compactRowOpposite E I i) = -compactRowCartanWeight a i := by
  rcases i with i | i | i <;> simp [compactRowCartanWeight, compactRowOpposite]

theorem compactRowCartanWeight_separates {E I : Type*} [Subsingleton E] [DecidableEq I]
    (i j : CompactRowIndex E I) (hij : i ≠ j) :
    ∃ a : I → ℂ, compactRowCartanWeight a i ≠ compactRowCartanWeight a j := by
  rcases i with i | i | i <;> rcases j with j | j | j
  · exact (hij (congrArg Sum.inl (Subsingleton.elim i j))).elim
  · exact ⟨Pi.single j 1, by simp [compactRowCartanWeight]⟩
  · exact ⟨Pi.single j 1, by simp [compactRowCartanWeight]⟩
  · exact ⟨Pi.single i 1, by simp [compactRowCartanWeight]⟩
  · have hne : i ≠ j := fun h ↦ hij (by rw [h])
    exact ⟨Pi.single i 1, by simp [compactRowCartanWeight, Ne.symm hne]⟩
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases h : i = j
    · subst j
      norm_num [compactRowCartanWeight]
    · simp [compactRowCartanWeight, Ne.symm h]
  · exact ⟨Pi.single i 1, by simp [compactRowCartanWeight]⟩
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases h : i = j
    · subst j
      norm_num [compactRowCartanWeight]
    · simp [compactRowCartanWeight, Ne.symm h]
  · have hne : i ≠ j := fun h ↦ hij (by rw [h])
    exact ⟨Pi.single i 1, by simp [compactRowCartanWeight, Ne.symm hne]⟩

def signatureCartanDiagonalCoordinate {E I F K : Type*} (t : I ⊕ K → ℂ) :
    OrthogonalCompactIndex E I F K → ℂ :=
  signatureCartanWeight (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k))

theorem signatureCartanDiagonalCoordinate_opposite {E I F K : Type*} (t : I ⊕ K → ℂ)
    (i : OrthogonalCompactIndex E I F K) :
    signatureCartanDiagonalCoordinate t (orthogonalCompactOpposite E I F K i) =
      -signatureCartanDiagonalCoordinate t i := by
  cases i <;> exact compactRowCartanWeight_opposite _ _

theorem signatureCartanDiagonalCoordinate_separates {E I F K : Type*}
    [Subsingleton E] [Subsingleton F] [DecidableEq I] [DecidableEq K]
    (i j : OrthogonalCompactIndex E I F K) (hij : i ≠ j)
    (hc : orthogonalRowColor E I F K i = orthogonalRowColor E I F K j) :
    ∃ t : I ⊕ K → ℂ, signatureCartanDiagonalCoordinate t i ≠ signatureCartanDiagonalCoordinate t j := by
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨a, ha⟩ := compactRowCartanWeight_separates i j (fun h ↦ hij (congrArg Sum.inl h))
    exact ⟨Sum.elim a 0, ha⟩
  · exact Bool.noConfusion hc
  · exact Bool.noConfusion hc
  · obtain ⟨a, ha⟩ := compactRowCartanWeight_separates i j (fun h ↦ hij (congrArg Sum.inr h))
    exact ⟨Sum.elim 0 a, ha⟩

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def signaturePairedDiagonal (t : I ⊕ K → ℂ) :
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) :=
  orthogonalPairingDiagonal _ (orthogonalCompactOpposite_involutive E I F K)
    (signatureCartanDiagonalCoordinate t) (signatureCartanDiagonalCoordinate_opposite t)

theorem signaturePairedDiagonal_theta (t : I ⊕ K → ℂ) :
    matrixTheta (orthogonalRowColor E I F K) (signaturePairedDiagonal E I F K t).val =
      (signaturePairedDiagonal E I F K t).val := by
  rw [matrixTheta_eq_self_iff]
  intro i j hc
  exact Matrix.diagonal_apply_ne _ (fun h ↦ hc (by rw [h]))

def signaturePairedDiagonalMap : (I ⊕ K → ℂ) →ₗ[ℂ]
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) where
  toFun := signaturePairedDiagonal E I F K
  map_add' a b := by
    apply Subtype.ext
    change Matrix.diagonal (signatureCartanDiagonalCoordinate (a + b)) =
      Matrix.diagonal (signatureCartanDiagonalCoordinate a) + Matrix.diagonal (signatureCartanDiagonalCoordinate b)
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rcases i with (e | i | i) | (f | k | k) <;>
      simp [signatureCartanDiagonalCoordinate, signatureCartanWeight, compactRowCartanWeight, add_comm]
  map_smul' z a := by
    apply Subtype.ext
    change Matrix.diagonal (signatureCartanDiagonalCoordinate (z • a)) =
      z • Matrix.diagonal (signatureCartanDiagonalCoordinate a)
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    rcases i with (e | i | i) | (f | k | k) <;>
      simp [signatureCartanDiagonalCoordinate, signatureCartanWeight, compactRowCartanWeight]

universe u
variable {E I F K : Type u} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

include hθ in
theorem exists_signatureCompactDiagonal (t : I ⊕ K → ℂ) :
    ∃ X : P.k, signatureCompactLieHom E I F K P X = signaturePairedDiagonal E I F K t := by
  exact (signatureCompactLieHom_image_iff E I F K P hθ _).mpr (signaturePairedDiagonal_theta E I F K t)

def signatureCompactDiagonal (t : I ⊕ K → ℂ) : P.k :=
  (exists_signatureCompactDiagonal P hθ t).choose

theorem signatureCompactDiagonal_image (t : I ⊕ K → ℂ) :
    signatureCompactLieHom E I F K P (signatureCompactDiagonal P hθ t) =
      signaturePairedDiagonal E I F K t :=
  (exists_signatureCompactDiagonal P hθ t).choose_spec

def signatureCompactDiagonalMap : (I ⊕ K → ℂ) →ₗ[ℂ] P.k where
  toFun := signatureCompactDiagonal P hθ
  map_add' a b := by
    apply signatureCompactLieHom_injective E I F K P
    rw [map_add, signatureCompactDiagonal_image, signatureCompactDiagonal_image,
      signatureCompactDiagonal_image]
    exact (signaturePairedDiagonalMap E I F K).map_add a b
  map_smul' z a := by
    apply signatureCompactLieHom_injective E I F K P
    rw [map_smul, signatureCompactDiagonal_image, signatureCompactDiagonal_image]
    exact (signaturePairedDiagonalMap E I F K).map_smul z a

end ClassicalFPP.SectionSix
