import ClassicalFPP.SectionFourTrivialCoarseBranching
import ClassicalFPP.SectionFourCompactLeviComplexPoints
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.CompactHopfIntegral
import ClassicalFPP.RationalSemisimple

/-! Complete reducibility for the actual complex compact block groups. -/

noncomputable section

open Matrix WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J] (label : Fin n → J)

private def compactBlockGrading : Fin n → ℝ := fun i ↦ (Fintype.equivFin J (label i)).val

private theorem compactBlockGrading_eq_iff (i j : Fin n) :
    compactBlockGrading label i = compactBlockGrading label j ↔ label i = label j := by
  change (((Fintype.equivFin J (label i)).val : ℝ) = (Fintype.equivFin J (label j)).val) ↔ _
  refine ⟨fun h ↦ (Fintype.equivFin J).injective (Fin.ext ?_), fun h ↦ by rw [h]⟩
  exact_mod_cast h
local notation "d" => compactBlockGrading label
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d
local notation "r" => compactLeviComplexRestriction n d
local notation "G" => Matrix.GeneralLinearGroup (Fin n) ℂ
local notation "E" => matrixBlockPointsEmbedding label
local notation "P" => WithConv (B →ₐ[ℂ] ℂ)
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points
local notation "f" => (compactContragredientEquiv : G ≃* G).toMonoidHom
local notation "Q" => compactLeviBlockPoints n d ℂ
private local instance : LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

private theorem matrixBlock_mem_of_compactPoint (p : P) : (Q p).val ∈ matrixBlockLie label := by
  have hc := (compactLeviBlockPoints_mem_range_iff n d ℂ (Q p)).mp ⟨p, rfl⟩
  have h := (commute_realDiagonal_iff_support d (Q p).val).mp hc
  intro i j hij
  exact h i j (fun he ↦ hij ((compactBlockGrading_eq_iff label i j).mp he))

private theorem matrixBlock_compactPoint_exists (g : G) (hg : g.val ∈ matrixBlockLie label) :
    ∃ p : P, Q p = g := by
  apply (compactLeviBlockPoints_mem_range_iff n d ℂ g).mpr
  apply (commute_realDiagonal_iff_support d g.val).mpr
  intro i j hij
  exact hg i j (fun h ↦ hij ((compactBlockGrading_eq_iff label i j).mpr h))

private theorem matrixBlock_embedding_supported (g : matrixBlockPoints label) :
    (E g).val ∈ matrixBlockLie label := by
  intro i j hij
  rw [matrixBlockPointsEmbedding_apply, dif_neg hij]

private theorem nativeCompactLevi_point (p : P) :
    N (toConv (p.ofConv.comp (r).toAlgHom)) = f (Q p) := by
  apply Units.ext
  rw [← lemma47NativeCompactHopfEquiv_atPoint, lemma47NativeCompactHopfEquiv_matrix]
  let g := p.ofConv.comp (r).toAlgHom
  let U := compactUniversalGeneralLinear n
  have hU : Matrix.GeneralLinearGroup.map g.toRingHom U = Q p := by
    apply Units.ext
    rw [compactLeviBlockPoints_matrix]
    change U.val.map g = (U.val.map (r).toAlgHom).map p.ofConv
    rw [Matrix.map_map]
    rfl
  have h := compactContragredientUnit_map g.toRingHom U
  rw [hU] at h
  exact (congrArg Units.val h).symm

private theorem nativeCompactLevi_point_exists (p : P) : ∃ g : matrixBlockPoints label, E g = f (Q p) := by
  have hs (q : P) : (f (Q q)).val ∈ matrixBlockLie label := by
    intro i j hij
    change ((Q q)⁻¹).val j i = 0
    rw [← map_inv]
    exact matrixBlock_mem_of_compactPoint label q⁻¹ j i (Ne.symm hij)
  apply matrixBlockPointsEmbedding_of_supported label _ (hs p)
  rw [← map_inv, ← map_inv]
  exact hs p⁻¹

/-- The original compact block matrices are the full complex points
of the compact Levi with its actual coordinate restriction. -/
def compactLeviPoints_to_matrixBlock : P →* matrixBlockPoints label where
  toFun p := (nativeCompactLevi_point_exists label p).choose
  map_one' := (matrixBlockPointsEmbedding_injective label) (by
    rw [(nativeCompactLevi_point_exists label 1).choose_spec, map_one, map_one, map_one])
  map_mul' p q := (matrixBlockPointsEmbedding_injective label) (by
    rw [(nativeCompactLevi_point_exists label (p * q)).choose_spec, map_mul, map_mul, map_mul,
      (nativeCompactLevi_point_exists label p).choose_spec,
      (nativeCompactLevi_point_exists label q).choose_spec])

@[simp] theorem compactLeviPoints_to_matrixBlock_embedding (p : P) :
    E (compactLeviPoints_to_matrixBlock label p) = f (Q p) :=
  (nativeCompactLevi_point_exists label p).choose_spec

private theorem compactLeviPoints_to_matrixBlock_bijective :
    Function.Bijective (compactLeviPoints_to_matrixBlock label) := by
  constructor
  · intro p q h
    have he : f (Q p) = f (Q q) :=
      (compactLeviPoints_to_matrixBlock_embedding label p).symm.trans
        ((congrArg E h).trans (compactLeviPoints_to_matrixBlock_embedding label q))
    exact compactLeviBlockPoints_injective n d ℂ (compactContragredientEquiv.injective he)
  · intro g
    have hs : (f (E g)).val ∈ matrixBlockLie label := by
      intro i j hij
      change ((E g)⁻¹).val j i = 0
      rw [← map_inv]
      exact matrixBlock_embedding_supported label g⁻¹ j i (Ne.symm hij)
    obtain ⟨p, hp⟩ := matrixBlock_compactPoint_exists label (f (E g)) hs
    refine ⟨p, (matrixBlockPointsEmbedding_injective label) ?_⟩
    rw [compactLeviPoints_to_matrixBlock_embedding, hp]
    exact compactContragredientUnit_involutive (E g)

/-- The block point representation is semisimple, using the separating
real compact points of the corresponding algebraic compact Levi. -/
theorem matrixBlockPointRepresentation_semisimple {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A₀ V) : Representation.IsSemisimpleRepresentation
      (matrixBlockPointRepresentation label c) := by
  let η := (MulEquiv.ofBijective (compactLeviPoints_to_matrixBlock label)
    (compactLeviPoints_to_matrixBlock_bijective label)).symm
  let c' := corestrictRationalComodule (r).toCoalgHom c
  have hred : IsLinearlyReductive B := CompactHecke.isLinearlyReductive_of_compactPoints
    (compactLeviRealPointHom n d) (continuous_compactLeviRealPointHom_evaluation n d)
    (compactLeviRealPointHom_separating n d)
  have hsep : SeparatingPointFamily (fun g ↦ (η g).ofConv) := by
    intro x y h
    apply compactLeviRealPointHom_separating n d
    intro g
    obtain ⟨u, hu⟩ := η.surjective (compactLeviRealPointHom n d g)
    change ((compactLeviRealPointHom n d g).ofConv x) = (compactLeviRealPointHom n d g).ofConv y
    rw [← hu]
    exact h u
  have hr := restriction_semisimple η.toMonoidHom hsep hred c'
  have he : (pointRepresentation c').comp η.toMonoidHom = matrixBlockPointRepresentation label c := by
    ext g v
    change atPoint (η g).ofConv c' v = atPoint ((lemma47NativePointOfMatrixHom n) (E g)).ofConv c v
    have hp : toConv ((η g).ofConv.comp (r).toAlgHom) = (lemma47NativePointOfMatrixHom n) (E g) := by
      apply lemma47NativePoint_injective n
      rw [nativeCompactLevi_point, ← compactLeviPoints_to_matrixBlock_embedding]
      change E (η.symm (η g)) = N (lemma47NativePointOfMatrix n (E g))
      rw [η.symm_apply_apply, lemma47NativePointOfMatrix_apply]
    exact (pairCoordinate_corestrict_atPoint (r) c (η g).ofConv v).trans
      (congrArg (fun p : WithConv (A →ₐ[ℂ] ℂ) ↦ atPoint p.ofConv c v) hp)
  exact he ▸ hr

end ClassicalFPP.SectionFour
