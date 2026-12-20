import ClassicalFPP.SectionSixStandardCompactCartan

/-! Plane coordinates on the constructed original compact Cartan. -/

noncomputable section
open Matrix LieAlgebra Module Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

def signaturePlaneIndex {E I F K : Type*} : I ⊕ K → OrthogonalCompactIndex E I F K
  | .inl i => .inl (.inr (.inl i))
  | .inr k => .inr (.inr (.inl k))

def signaturePlaneCoordinates (E I F K : Type*) :
    Matrix (OrthogonalCompactIndex E I F K) (OrthogonalCompactIndex E I F K) ℂ →ₗ[ℂ] (I ⊕ K → ℂ) where
  toFun X p := X (signaturePlaneIndex p) (signaturePlaneIndex p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Matrices

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem signaturePlaneCoordinates_diagonal (t : I ⊕ K → ℂ) :
    signaturePlaneCoordinates E I F K (Matrix.diagonal (signatureCartanDiagonalCoordinate t)) = t := by
  ext p
  cases p <;> simp [signaturePlaneCoordinates, signaturePlaneIndex,
    signatureCartanDiagonalCoordinate, signatureCartanWeight, compactRowCartanWeight]

theorem orthogonalPairing_fixed_diagonal_zero
    {J : Type*} [Fintype J] [DecidableEq J] (opp : J → J) (ho : Function.Involutive opp)
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (i : J) (hi : opp i = i) : X.val i i = 0 := by
  have he := (mem_orthogonalPairingLieAlgebra_iff opp ho X.val).mp X.property i i
  rw [hi] at he
  have hz : (2 : ℂ) * X.val i i = 0 := by
    simpa only [two_mul] using eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem signaturePairedDiagonal_reconstruct
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)))
    (hX : X.val.IsDiag) :
    X.val = Matrix.diagonal (signatureCartanDiagonalCoordinate (signaturePlaneCoordinates E I F K X.val)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    rcases i with (e | i | i) | (f | k | k)
    · change X.val (.inl (.inl e)) (.inl (.inl e)) = 0
      exact orthogonalPairing_fixed_diagonal_zero _ (orthogonalCompactOpposite_involutive E I F K) X _ rfl
    · rfl
    · change X.val (.inl (.inr (.inr i))) (.inl (.inr (.inr i))) =
        -X.val (.inl (.inr (.inl i))) (.inl (.inr (.inl i)))
      exact (mem_orthogonalPairingLieAlgebra_iff _ (orthogonalCompactOpposite_involutive E I F K)
        X.val).mp X.property (.inl (.inr (.inl i))) (.inl (.inr (.inl i)))
    · change X.val (.inr (.inl f)) (.inr (.inl f)) = 0
      exact orthogonalPairing_fixed_diagonal_zero _ (orthogonalCompactOpposite_involutive E I F K) X _ rfl
    · rfl
    · change X.val (.inr (.inr (.inr k))) (.inr (.inr (.inr k))) =
        -X.val (.inr (.inr (.inl k))) (.inr (.inr (.inl k)))
      exact (mem_orthogonalPairingLieAlgebra_iff _ (orthogonalCompactOpposite_involutive E I F K)
        X.val).mp X.property (.inr (.inr (.inl k))) (.inr (.inr (.inl k)))
  · rw [hX hij, Matrix.diagonal_apply_ne _ hij]

end Matrices

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))

def signatureStandardCartanCoordinateMap :
    signatureStandardCompactCartan E I F K P →ₗ[ℂ] (I ⊕ K → ℂ) :=
  (signaturePlaneCoordinates E I F K).comp
    (((skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix
      (orthogonalCompactOpposite E I F K))).incl.toLinearMap.comp
        (signatureCompactLieHom E I F K P).toLinearMap).comp
          (signatureStandardCompactCartan E I F K P).incl.toLinearMap)

theorem signatureStandardCartanCoordinateMap_injective :
    Function.Injective (signatureStandardCartanCoordinateMap E I F K P) := by
  intro X Y he
  apply Subtype.ext
  apply signatureCompactLieHom_injective E I F K P
  apply Subtype.ext
  rw [signaturePairedDiagonal_reconstruct E I F K _ X.property,
    signaturePairedDiagonal_reconstruct E I F K _ Y.property]
  change signaturePlaneCoordinates E I F K (signatureCompactLieHom E I F K P X.val).val =
    signaturePlaneCoordinates E I F K (signatureCompactLieHom E I F K P Y.val).val at he
  rw [he]

theorem signatureStandardCartanCoordinateMap_surjective
    (hθ : P.theta = signatureRealCartan E I F K) :
    Function.Surjective (signatureStandardCartanCoordinateMap E I F K P) := by
  intro t
  refine ⟨⟨signatureCompactDiagonalMap P hθ t,
    signatureCompactDiagonal_mem_standardCartan E I F K P hθ t⟩, ?_⟩
  change signaturePlaneCoordinates E I F K
    (signatureCompactLieHom E I F K P (signatureCompactDiagonal P hθ t)).val = t
  rw [signatureCompactDiagonal_image]
  exact signaturePlaneCoordinates_diagonal E I F K t

def signatureStandardCompactCartanEquiv
    (hθ : P.theta = signatureRealCartan E I F K) :
    signatureStandardCompactCartan E I F K P ≃ₗ[ℂ] (I ⊕ K → ℂ) :=
  LinearEquiv.ofBijective (signatureStandardCartanCoordinateMap E I F K P)
    ⟨signatureStandardCartanCoordinateMap_injective E I F K P,
      signatureStandardCartanCoordinateMap_surjective E I F K P hθ⟩

theorem signatureStandardCompactCartanEquiv_matrix
    (hθ : P.theta = signatureRealCartan E I F K)
    (T : signatureStandardCompactCartan E I F K P) :
    (signatureCompactLieHom E I F K P T.val).val =
      Matrix.diagonal (signatureCartanDiagonalCoordinate (signatureStandardCompactCartanEquiv E I F K P hθ T)) :=
  signaturePairedDiagonal_reconstruct E I F K _ T.property

def signatureStandardCompactCartanBasis (hθ : P.theta = signatureRealCartan E I F K) :
    Basis (I ⊕ K) ℂ (signatureStandardCompactCartan E I F K P) :=
  Basis.ofEquivFun (signatureStandardCompactCartanEquiv E I F K P hθ)

def signatureStandardCompactWeight (p : I ⊕ K) :
    Module.Dual ℂ (signatureStandardCompactCartan E I F K P) :=
  (LinearMap.proj p).comp (signatureStandardCartanCoordinateMap E I F K P)

theorem signatureStandardCompactWeight_diagonal
    (hθ : P.theta = signatureRealCartan E I F K)
    (T : signatureStandardCompactCartan E I F K P) :
    (signatureCompactLieHom E I F K P T.val).val = Matrix.diagonal
      (fun i ↦ signatureCartanWeight
        (fun j ↦ signatureStandardCompactWeight E I F K P (.inl j))
        (fun k ↦ signatureStandardCompactWeight E I F K P (.inr k)) i T) := by
  rw [signatureStandardCompactCartanEquiv_matrix E I F K P hθ T]
  congr 1
  funext i
  rcases i with (e | i | i) | (f | k | k) <;> rfl

end ClassicalFPP.SectionSix
