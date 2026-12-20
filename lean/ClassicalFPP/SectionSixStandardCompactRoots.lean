import ClassicalFPP.SectionSixStandardCompactCoordinates

/-! The actual compact roots with the constructed standard Cartan coordinates. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))

def signatureStandardCompactDualBasis (hθ : P.theta = signatureRealCartan E I F K) :
    Basis (I ⊕ K) ℂ (Module.Dual ℂ (signatureStandardCompactCartan E I F K P)) :=
  (signatureStandardCompactCartanBasis E I F K P hθ).dualBasis

theorem signatureStandardCompactDualBasis_apply
    (hθ : P.theta = signatureRealCartan E I F K) (p : I ⊕ K) :
    signatureStandardCompactDualBasis E I F K P hθ p = signatureStandardCompactWeight E I F K P p := by
  ext T
  change (Basis.ofEquivFun (signatureStandardCompactCartanEquiv E I F K P hθ)).dualBasis p T = _
  rw [Basis.dualBasis_apply, Basis.ofEquivFun_repr_apply]
  rfl

theorem signature_standard_compact_roots [Subsingleton E] [Subsingleton F]
    (hθ : P.theta = signatureRealCartan E I F K) :
    letI := isCartanSubalgebra_signatureStandardCompactCartan E I F K P hθ
    Set.range (fun α : (signatureStandardCompactCartan E I F K P).root ↦ α.val.toLinear) =
      compactRowCoordinateRoots E (fun i ↦ signatureStandardCompactWeight E I F K P (.inl i)) ∪
        compactRowCoordinateRoots F (fun k ↦ signatureStandardCompactWeight E I F K P (.inr k)) := by
  letI := isCartanSubalgebra_signatureStandardCompactCartan E I F K P hθ
  rw [compactRoot_range_eq_matrix_differences (signatureStandardCompactCartan E I F K P)
    _ (orthogonalCompactOpposite_involutive E I F K) _ (signatureCompactLieHom E I F K P)
    (signatureCompactLieHom_injective E I F K P)
    (signatureCartanWeight (fun i ↦ signatureStandardCompactWeight E I F K P (.inl i))
      (fun k ↦ signatureStandardCompactWeight E I F K P (.inr k)))
    (signatureStandardCompactWeight_diagonal E I F K P hθ)
    (signatureCompactLieHom_theta E I F K P hθ) (signatureCompact_rootVector_lift E I F K P hθ)]
  exact signature_matrix_root_differences _ _

variable (D : CompactWeightData P)

def signatureChosenCompactCartanEquiv (hθ : P.theta = signatureRealCartan E I F K)
    (hD : D.h = signatureStandardCompactCartan E I F K P) : D.h ≃ₗ[ℂ] (I ⊕ K → ℂ) :=
  (LieEquiv.ofEq D.h (signatureStandardCompactCartan E I F K P)
    (congrArg SetLike.coe hD)).toLinearEquiv.trans (signatureStandardCompactCartanEquiv E I F K P hθ)

def signatureChosenCompactWeight (hθ : P.theta = signatureRealCartan E I F K)
    (hD : D.h = signatureStandardCompactCartan E I F K P) (p : I ⊕ K) : Module.Dual ℂ D.h :=
  (LinearMap.proj p).comp (signatureChosenCompactCartanEquiv E I F K P D hθ hD).toLinearMap

def signatureChosenCompactDualBasis (hθ : P.theta = signatureRealCartan E I F K)
    (hD : D.h = signatureStandardCompactCartan E I F K P) : Basis (I ⊕ K) ℂ (Module.Dual ℂ D.h) :=
  (Basis.ofEquivFun (signatureChosenCompactCartanEquiv E I F K P D hθ hD)).dualBasis

theorem signatureChosenCompactDualBasis_apply (hθ : P.theta = signatureRealCartan E I F K)
    (hD : D.h = signatureStandardCompactCartan E I F K P) (p : I ⊕ K) :
    signatureChosenCompactDualBasis E I F K P D hθ hD p =
      signatureChosenCompactWeight E I F K P D hθ hD p := by
  ext T
  rw [signatureChosenCompactDualBasis, Basis.dualBasis_apply, Basis.ofEquivFun_repr_apply]
  rfl

theorem signatureChosenCompactWeight_diagonal (hθ : P.theta = signatureRealCartan E I F K)
    (hD : D.h = signatureStandardCompactCartan E I F K P) (T : D.h) :
    (signatureCompactLieHom E I F K P T.val).val = Matrix.diagonal
      (fun i ↦ signatureCartanWeight
        (fun j ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inl j))
        (fun k ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inr k)) i T) := by
  let T' := LieEquiv.ofEq D.h (signatureStandardCompactCartan E I F K P) (congrArg SetLike.coe hD) T
  have he := signatureStandardCompactCartanEquiv_matrix E I F K P hθ T'
  change (signatureCompactLieHom E I F K P T.val).val =
    Matrix.diagonal (signatureCartanDiagonalCoordinate (signatureChosenCompactCartanEquiv E I F K P D hθ hD T)) at he
  rw [he]
  congr 1
  funext i
  rcases i with (e | i | i) | (f | k | k) <;> rfl

theorem signature_chosen_compact_roots (hθ : P.theta = signatureRealCartan E I F K)
    (hD : D.h = signatureStandardCompactCartan E I F K P) :
    Set.range (fun α : D.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots E (fun i ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inl i)) ∪
        compactRowCoordinateRoots F (fun k ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inr k)) := by
  rw [compactRoot_range_eq_matrix_differences D.h _ (orthogonalCompactOpposite_involutive E I F K)
    _ (signatureCompactLieHom E I F K P) (signatureCompactLieHom_injective E I F K P)
    (signatureCartanWeight (fun i ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inl i))
      (fun k ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inr k)))
    (signatureChosenCompactWeight_diagonal E I F K P D hθ hD)
    (signatureCompactLieHom_theta E I F K P hθ) (signatureCompact_rootVector_lift E I F K P hθ)]
  exact signature_matrix_root_differences _ _

theorem signature_chosen_compact_rho (hθ : P.theta = signatureRealCartan E I F K)
    (hD : D.h = signatureStandardCompactCartan E I F K P) :
    D.rho = (1 / 2 : ℂ) • ∑ ν ∈
      (compactMatrixRootWeights (orthogonalCompactOpposite E I F K)
        (orthogonalRowColor E I F K)
        (signatureCartanWeight (fun i ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inl i))
          (fun k ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inr k)))).filter
            (fun ν ↦ 0 < (ν D.positiveElement).re), ν := by
  exact compactCartan_halfSum_eq_matrix_sum D.h _ (orthogonalCompactOpposite_involutive E I F K)
    _ (signatureCompactLieHom E I F K P) (signatureCompactLieHom_injective E I F K P)
    (signatureCartanWeight (fun i ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inl i))
      (fun k ↦ signatureChosenCompactWeight E I F K P D hθ hD (.inr k)))
    (signatureChosenCompactWeight_diagonal E I F K P D hθ hD)
    (signatureCompactLieHom_theta E I F K P hθ) (signatureCompact_rootVector_lift E I F K P hθ)
    D.positiveElement

end ClassicalFPP.SectionSix
