import ClassicalFPP.OriginalCompactHighestGrading
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourCentralExterior
import ClassicalFPP.SectionFourMatrixHighestIntertwiner

/-! The original compact type of highest weight (1^k,0^(n-k))
embeds into its stated exterior power with the actual matrix differential. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups ClassicalFPP.LieCochain
open scoped BigOperators Classical TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

/-- The ordinary infinitesimal action on the exterior power. -/
def centralExteriorMatrixAction (n k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (⋀[ℂ]^k (Fin n → ℂ)) :=
  (exteriorActionLieHom k).comp
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)).toAlgHom.toLieHom

theorem centralExteriorMatrixAction_apply (n k : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) (v : ⋀[ℂ]^k (Fin n → ℂ)) :
    centralExteriorMatrixAction n k X v = exteriorAction X.toLin' k v := rfl

/-- The original rational compact highest type maps injectively into
the actual exterior power, intertwining every native matrix operator. -/
theorem original_compact_exterior_highest_embedding {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ)))) :
    ∃ f : (Fin δ.dim → ℂ) →ₗ[ℂ] (⋀[ℂ]^k (Fin (n + 1) → ℂ)),
      Function.Injective f ∧
      (∃ v, v ≠ 0 ∧ f v = centralExteriorHighestVector hk) ∧ ∀ X v,
        f (originalCompactMatrixAction (n + 1) δ.action X v) =
          exteriorAction X.toLin' k (f v) := by
  let M := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  let W := ⋀[ℂ]^k (Fin (n + 1) → ℂ)
  let ρ := originalCompactMatrixAction (n + 1) δ.action
  let σ := centralExteriorMatrixAction (n + 1) k
  letI : LieRingModule M (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ ρ
  letI : LieModule ℂ M (Fin δ.dim → ℂ) := LieModule.compLieHom _ ρ
  letI : LieRingModule M W := LieRingModule.compLieHom _ σ
  letI : LieModule ℂ M W := LieModule.compLieHom _ σ
  letI : LieModule.IsIrreducible ℂ M (Fin δ.dim → ℂ) :=
    originalCompactType_matrixLieIrreducible_algebraic n
      (compactCoordinateAlgebraicPointsSeparate (n + 1)) δ
      (compactOriginalCoordinate_connected (n + 1))
  let ν : Fin (n + 1) → ℤ := fun i ↦ if i.val < k then 1 else 0
  have hν : Antitone ν := by
    intro i j hij
    change (if j.val < k then (1 : ℤ) else 0) ≤ if i.val < k then 1 else 0
    change i.val ≤ j.val at hij
    split_ifs <;> omega
  obtain ⟨v, hv, hD, hE⟩ := originalCompactMatrixAction_hasHighestWeight (n + 1) δ ν hδ
  let t := centralExteriorHighestVector hk
  have ht : t ≠ 0 := centralExteriorHighestVector_ne_zero hk
  have hvD (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • v := by
    have h := hD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  have htD (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), t⁆ = matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • t := by
    change exteriorAction H.val.toLin' k t =
      (∑ i, (ν i : ℂ) * H.val i i) • t
    have h := centralExteriorHighestVector_diagonal hk H.val.diag
    rw [H.property.diagonal_diag] at h
    simpa only [t, ν, Int.cast_ite, Int.cast_one, Int.cast_zero, Matrix.diag] using h
  have htE (i j : Fin (n + 1)) (hij : i < j) :
      ⁅Matrix.single i j (1 : ℂ), t⁆ = 0 :=
    centralExteriorHighestVector_upper hk i j hij
  obtain ⟨F, hFv, hF⟩ := matrix_highest_vector_intertwiner ν hν v hv t ht hvD hE htD htE
  refine ⟨F.toLinearMap, hF, ⟨v, hv, hFv⟩, ?_⟩
  intro X w
  exact F.map_lie X w

theorem original_compact_exterior_embedding {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ)))) :
    ∃ f : (Fin δ.dim → ℂ) →ₗ[ℂ] (⋀[ℂ]^k (Fin (n + 1) → ℂ)),
      Function.Injective f ∧ ∀ X v,
        f (originalCompactMatrixAction (n + 1) δ.action X v) =
          exteriorAction X.toLin' k (f v) := by
  obtain ⟨f, hf, _, he⟩ := original_compact_exterior_highest_embedding hk δ hδ
  exact ⟨f, hf, he⟩

end ClassicalFPP.SectionFour
