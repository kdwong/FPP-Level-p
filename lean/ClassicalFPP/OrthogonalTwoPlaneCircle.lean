import ClassicalFPP.OrthogonalIsotropicStabilizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.OrthogonalIsotropicGraph

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)

/-- The ordered positive plane has no residual coordinates. -/
def positivePlaneCoordinates :
    Fin 2 ⊕ Fin (Fintype.card (Fin 2) - 2) ≃ Fin 2 := by
  letI : IsEmpty (Fin (Fintype.card (Fin 2) - 2)) := ⟨fun i ↦ by
    have hi : i.val < 0 := by simpa using i.isLt
    omega⟩
  exact Equiv.sumEmpty _ _

theorem positivePlaneRotation_matrix (t : ℝ) :
    (typeACompactPlaneRotation positivePlaneCoordinates t).val = (sl2Rotation t).val := by
  ext i j
  simp [typeACompactPlaneRotation_matrix, positivePlaneCoordinates, Matrix.submatrix]

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- The same compact stabilizer in the original ordered negative coordinates. -/
def reindexedCompactInclusion (e : Fin 2 ⊕ J ≃ I) :
    (SO[Fin 2] × SO[J]) →* (SO[Fin 2] × SO[I]) :=
  ((MonoidHom.id SO[Fin 2]).prodMap (specialOrthogonalReindex e).toMonoidHom).comp
    compactInclusion

theorem reindexedCompactInclusion_rotation (e : Fin 2 ⊕ J ≃ I) (t : ℝ) :
    reindexedCompactInclusion e (typeACompactPlaneRotation positivePlaneCoordinates t, 1) =
      (typeACompactPlaneRotation positivePlaneCoordinates t, typeACompactPlaneRotation e t) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (Matrix.fromBlocks (typeACompactPlaneRotation positivePlaneCoordinates t).val
      0 0 1).submatrix e.symm e.symm = _
    rw [positivePlaneRotation_matrix, typeACompactPlaneRotation_matrix]

variable {n : ℕ} {K L : Type*} [Group K] [Group L]
  [TopologicalSpace K] [TopologicalSpace L] [IsTopologicalGroup K] [IsTopologicalGroup L]

local notation "N[" m "]" => Fin (m + 1)
local notation "R[" m "]" => Fin (Fintype.card N[m] - 2)

/-- The inverse image of the full geometric compact stabilizer under the original covers. -/
def coveredCompactStabilizer
    (C₀ : RealCoveringGroup.AlgebraicDoubleCover SO[Fin 2] K)
    (C₁ : RealCoveringGroup.AlgebraicDoubleCover SO[N[n]] L) (e : Fin 2 ⊕ R[n] ≃ N[n]) :
    Subgroup (K × L) :=
  (reindexedCompactInclusion e).range.comap (C₀.proj.prodMap C₁.proj)

theorem coveredCompactStabilizer_mem_iff
    (C₀ : RealCoveringGroup.AlgebraicDoubleCover SO[Fin 2] K)
    (C₁ : RealCoveringGroup.AlgebraicDoubleCover SO[N[n]] L) (e : Fin 2 ⊕ R[n] ≃ N[n])
    (q : K × L) :
    q ∈ coveredCompactStabilizer C₀ C₁ e ↔
      ∀ x : Fin 2 ⊕ (Fin 2 ⊕ R[n]) → ℝ, x ∈ isotropicGraph →
        compactAction (C₀.proj q.1, (specialOrthogonalReindex e).symm (C₁.proj q.2)) x
          ∈ isotropicGraph := by
  rw [← mem_range_compactInclusion_iff]
  change (C₀.proj q.1, C₁.proj q.2) ∈ (reindexedCompactInclusion e).range ↔ _
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h₀ := congrArg Prod.fst hu
    refine Prod.ext h₀ ?_
    apply (specialOrthogonalReindex e).injective
    rw [(specialOrthogonalReindex e).apply_symm_apply]
    exact congrArg Prod.snd hu
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h₀ := congrArg Prod.fst hu
    have h₁ := congrArg (specialOrthogonalReindex e) (congrArg Prod.snd hu)
    refine Prod.ext h₀ ?_
    change specialOrthogonalReindex e (compactInclusion u).2 = _
    exact h₁.trans ((specialOrthogonalReindex e).apply_symm_apply _)

variable (C₀ : RealCoveringGroup.AlgebraicDoubleCover SO[Fin 2] K)
  (C₁ : RealCoveringGroup.AlgebraicDoubleCover SO[N[n]] L)
  (hp₀ : IsCoveringMap (C₀.proj : K → SO[Fin 2]))
  (hp₁ : IsCoveringMap (C₁.proj : L → SO[N[n]])) (e : Fin 2 ⊕ R[n] ≃ N[n])

theorem lifted_pair_mem_compactStabilizer (t : ℝ) :
    (typeACoveredCompactPlaneRotation C₀ hp₀ positivePlaneCoordinates t,
      typeACoveredCompactPlaneRotation C₁ hp₁ e t) ∈
        coveredCompactStabilizer C₀ C₁ e := by
  refine ⟨(typeACompactPlaneRotation positivePlaneCoordinates t, 1), ?_⟩
  exact (reindexedCompactInclusion_rotation e t).trans
    (Prod.ext (typeACoveredCompactPlaneRotation_proj C₀ hp₀ positivePlaneCoordinates t).symm
      (typeACoveredCompactPlaneRotation_proj C₁ hp₁ e t).symm)

/-- The actual based diagonal rotation, with both covering coordinates retained. -/
def coveredDiagonalCircle : ContinuousMap ℝ (coveredCompactStabilizer C₀ C₁ e) :=
  ⟨fun t ↦ ⟨(typeACoveredCompactPlaneRotation C₀ hp₀ positivePlaneCoordinates t,
      typeACoveredCompactPlaneRotation C₁ hp₁ e t),
        lifted_pair_mem_compactStabilizer C₀ C₁ hp₀ hp₁ e t⟩,
    ((typeACoveredCompactPlaneRotation C₀ hp₀ positivePlaneCoordinates).continuous.prodMk
      (typeACoveredCompactPlaneRotation C₁ hp₁ e).continuous).subtype_mk _⟩

theorem coveredDiagonalCircle_zero : coveredDiagonalCircle C₀ C₁ hp₀ hp₁ e 0 = 1 := by
  apply Subtype.ext
  exact Prod.ext (typeACoveredCompactPlaneRotation_zero C₀ hp₀ _)
    (typeACoveredCompactPlaneRotation_zero C₁ hp₁ _)

theorem coveredDiagonalCircle_add (s t : ℝ) :
    coveredDiagonalCircle C₀ C₁ hp₀ hp₁ e (s + t) =
      coveredDiagonalCircle C₀ C₁ hp₀ hp₁ e s * coveredDiagonalCircle C₀ C₁ hp₀ hp₁ e t := by
  apply Subtype.ext
  exact Prod.ext (typeACoveredCompactPlaneRotation_add C₀ hp₀ _ s t)
    (typeACoveredCompactPlaneRotation_add C₁ hp₁ _ s t)

theorem coveredDiagonalCircle_four_pi :
    coveredDiagonalCircle C₀ C₁ hp₀ hp₁ e (4 * Real.pi) = 1 := by
  apply Subtype.ext
  exact Prod.ext (typeACoveredCompactPlaneRotation_four_pi C₀ hp₀ _)
    (typeACoveredCompactPlaneRotation_four_pi C₁ hp₁ _)

theorem coveredDiagonalCircle_second (t : ℝ) :
    (coveredDiagonalCircle C₀ C₁ hp₀ hp₁ e t).val.2 =
      typeACoveredCompactPlaneRotation C₁ hp₁ e t := rfl

theorem coveredDiagonalCircle_second_proj (t : ℝ) :
    C₁.proj (coveredDiagonalCircle C₀ C₁ hp₀ hp₁ e t).val.2 =
      typeACompactPlaneRotation e t :=
  typeACoveredCompactPlaneRotation_proj C₁ hp₁ e t

end ClassicalFPP.OrthogonalIsotropicGraph
