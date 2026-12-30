import ClassicalFPP.PairedRowCoordinates
import ClassicalFPP.SectionSixCompactRho

/-! The compact roots on the two original orthogonal rows. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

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
