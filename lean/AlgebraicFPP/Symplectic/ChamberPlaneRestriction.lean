import AlgebraicFPP.Symplectic.ChamberCompactPermutations
import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.SectionFiveQuaternionicRationalLie
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.RationalPointHomBialgebra

/-! The two-coordinate compact subgroup, its differential and its permutation of the two coordinates. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s : ℕ}

abbrev exchangePlanePoint (e : Fin 2 ↪ Fin s) (R : Type) [CommRing R] :
    Matrix.symplecticGroup (Fin 2) R →* Matrix.symplecticGroup (Fin s) R :=
  (symplecticReindex (exchangePlaneIndexEquiv e)).toMonoidHom.comp
    (symplecticDirectSum.comp ((MonoidHom.id _).prod 1))

theorem hMatrixReindexMap {I J R R' : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing R']
    (p : I ≃ J) (M : Matrix I I R) (f : R → R') :
    (Matrix.reindexAlgEquiv R R p M).map f =
      Matrix.reindexAlgEquiv R' R' p (M.map f) := rfl

abbrev planeCoordinate := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 2

abbrev planeUniversal : Matrix.symplecticGroup (Fin 2) planeCoordinate :=
  ⟨Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks 2 planeCoordinate (quaternionicCompactUniversal 2).val,
    quaternionicCompactUniversal_symplectic 2⟩

abbrev planeCoordinateRestriction (e : Fin 2 ↪ Fin s) :=
  quaternionicCompactComplexEval s (exchangePlanePoint e planeCoordinate planeUniversal)

theorem hPlaneCoordinateMatrix (e : Fin 2 ↪ Fin s) :
    Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s planeCoordinate
      ((quaternionicCompactUniversal s).val.map (planeCoordinateRestriction e)) =
      (exchangePlanePoint e planeCoordinate planeUniversal).val :=
  quaternionicCompactComplexEval_matrix s _

theorem hPlaneCoordinatePoint (e : Fin 2 ↪ Fin s) (p : planeCoordinate →ₐ[ℂ] ℂ) :
    p.comp (planeCoordinateRestriction e) =
      quaternionicCompactComplexEval s (exchangePlanePoint e ℂ
        (quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p))) := by
  apply quaternionicCompactUpperCoordinate_ext s
  apply (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s ℂ).injective
  rw [quaternionicCompactComplexEval_matrix]
  have hp : planeUniversal.val.map p =
      (quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p)).val :=
    (quaternionicCompactSymplecticPointHom_matrix 2 (WithConv.toConv p)).symm
  change (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s planeCoordinate
    ((quaternionicCompactUniversal s).val.map (planeCoordinateRestriction e))).map p =
      (exchangePlanePoint e ℂ (quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p))).val
  rw [hPlaneCoordinateMatrix]
  let C := ExchangePlaneComplement e
  let k := exchangePlaneIndexEquiv e
  change (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumCongr k k)
    (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm
      (Matrix.fromBlocks planeUniversal.val 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) planeCoordinate)))).map p = _
  rw [hMatrixReindexMap, hMatrixReindexMap, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero p),
    Matrix.map_zero _ (map_zero p), Matrix.map_one _ (map_zero p) (map_one p), hp]
  rfl

abbrev planeRestriction (e : Fin 2 ↪ Fin s) :=
  bialgHomOfPointHom (quaternionicCompactAlgebraicPointsSeparate 2)
    (planeCoordinateRestriction e)
    ((quaternionicCompactSymplecticPointEquiv s).symm.toMonoidHom.comp
      ((exchangePlanePoint e ℂ).comp (quaternionicCompactSymplecticPointHom 2))) (by
      intro p
      change ((quaternionicCompactSymplecticPointEquiv s).symm
        (exchangePlanePoint e ℂ (quaternionicCompactSymplecticPointHom 2 p))).ofConv =
          p.ofConv.comp (planeCoordinateRestriction e)
      rw [quaternionicCompactSymplecticPointEquiv_symm]
      exact (hPlaneCoordinatePoint e p.ofConv).symm)

theorem hPlaneRestrictionTangent (e : Fin 2 ↪ Fin s)
    (D : AlgebraicGroupLieAlgebra ℂ planeCoordinate) :
    quaternionicCompactDefiningLieEquiv s (coordinateTangentMap (planeRestriction e) D) =
      exchangePlaneLeviLieHom e (quaternionicCompactDefiningLieEquiv 2 D, 0) := by
  let ℓ := tangentFunctional planeCoordinate D
  have hℓ₀ : ℓ 0 = 0 := map_zero _
  have hℓ₁ : ℓ 1 = 0 := by
    change (Coalgebra.counit (R := ℂ)) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  let C := ExchangePlaneComplement e
  let k := exchangePlaneIndexEquiv e
  have hOne : (1 : Matrix (C ⊕ C) (C ⊕ C) planeCoordinate).map ℓ = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hℓ₀, hℓ₁]
  have hPlane : planeUniversal.val.map ℓ = (quaternionicCompactDefiningLieEquiv 2 D).val := by
    have h := quaternionicCompactDefiningMatrixLieHom_apply 2 D
    change (quaternionicCompactDefiningLieEquiv 2 D).val =
      Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks 2 ℂ ((quaternionicCompactUniversal 2).val.map ℓ) at h
    exact h.symm
  apply Subtype.ext
  change quaternionicCompactDefiningMatrixLieHom s (coordinateTangentMap (planeRestriction e) D) = _
  rw [quaternionicCompactDefiningMatrixLieHom_apply, coordinateTangentMap_functional]
  change (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks s planeCoordinate
    ((quaternionicCompactUniversal s).val.map (planeCoordinateRestriction e))).map ℓ = _
  rw [hPlaneCoordinateMatrix]
  change (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumCongr k k)
    (Matrix.reindexAlgEquiv planeCoordinate planeCoordinate (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm
      (Matrix.fromBlocks planeUniversal.val 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) planeCoordinate)))).map ℓ = _
  rw [hMatrixReindexMap, hMatrixReindexMap, Matrix.fromBlocks_map, Matrix.map_zero _ hℓ₀,
    Matrix.map_zero _ hℓ₀, hOne, hPlane]
  rfl

theorem hLowestExchangePlaneStable
    (lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra s)) (e : Fin 2 ↪ Fin s)
    (K : Submodule ℂ (Fin lowestNegativeType.dim → ℂ))
    (hK : ∀ (X : exchangeLie) u, u ∈ K →
      quaternionicCompactMatrixAction s lowestNegativeType.action
        (exchangePlaneLeviLieHom e (X, 0)) u ∈ K)
    (g : Matrix.symplecticGroup (Fin 2) ℂ) (u : Fin lowestNegativeType.dim → ℂ) (hu : u ∈ K) :
    quaternionicCompactSymplecticRepresentation s lowestNegativeType.action (exchangePlanePoint e ℂ g) u ∈ K := by
  let f := planeRestriction e
  let c := corestrictRationalComodule f.toCoalgHom lowestNegativeType.action
  letI := c
  have hLie (D : AlgebraicGroupLieAlgebra ℂ planeCoordinate)
      (v : Fin lowestNegativeType.dim → ℂ) :
      lieAction (Fin lowestNegativeType.dim → ℂ) D v =
        quaternionicCompactMatrixAction s lowestNegativeType.action
          (exchangePlaneLeviLieHom e (quaternionicCompactDefiningLieEquiv 2 D, 0)) v := by
    have hD := congrArg (quaternionicCompactDefiningLieEquiv s).symm
      (hPlaneRestrictionTangent e D)
    rw [LieEquiv.symm_apply_apply] at hD
    change LinearMap.tensorComponent (tangentFunctional planeCoordinate D)
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (lowestNegativeType.action.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    change LinearMap.tensorComponent
      ((tangentFunctional planeCoordinate D).comp f.toCoalgHom.toLinearMap)
        (lowestNegativeType.action.coact v) = _
    rw [← coordinateTangentMap_functional f D, hD]
    rfl
  have hStable (D : AlgebraicGroupLieAlgebra ℂ planeCoordinate)
      (v : Fin lowestNegativeType.dim → ℂ) (hv : v ∈ K) :
      lieAction (Fin lowestNegativeType.dim → ℂ) D v ∈ K := by
    rw [hLie]
    exact hK _ v hv
  let N := quaternionicCompactLieStableSubcomodule 2 K hStable
  let p := (quaternionicCompactSymplecticPointEquiv 2).symm g
  let v : N := ⟨u, hu⟩
  have hp : quaternionicCompactSymplecticPointHom 2 (WithConv.toConv p.ofConv) = g :=
    (quaternionicCompactSymplecticPointEquiv 2).apply_symm_apply g
  have hmem : atPoint p.ofConv c u ∈ K := by
    have h := atPoint_natural p.ofConv N.subtype.toLinearMap N.subtype.map_coact v
    exact h.symm ▸ (atPoint p.ofConv N.instComodule v).property
  rw [SectionFour.pairCoordinate_corestrict_atPoint f lowestNegativeType.action] at hmem
  change atPoint (p.ofConv.comp (planeCoordinateRestriction e)) lowestNegativeType.action u ∈ K at hmem
  rw [hPlaneCoordinatePoint, hp] at hmem
  simpa only [quaternionicCompactSymplecticRepresentation_apply] using hmem

theorem hExchangePlanePointSwap (e : Fin 2 ↪ Fin s) :
    exchangePlanePoint e ℂ
      (endQuaternionSymplecticHom 2 (endQuaternionPermutation (Equiv.swap (0 : Fin 2) 1))) =
    endQuaternionSymplecticHom s (endQuaternionPermutation (Equiv.swap (e 0) (e 1))) := by
  let C := ExchangePlaneComplement e
  let k := exchangePlaneIndexEquiv e
  let π := Equiv.swap (e 0) (e 1)
  let π₂ := Equiv.swap (0 : Fin 2) 1
  have hleft (i : Fin 2) : π.symm (k (.inl i)) = k (.inl (π₂.symm i)) := by
    fin_cases i <;> simp [π, π₂, k, exchangePlaneIndexEquiv_left]
  have hright (i : C) : π.symm (k (.inr i)) = k (.inr i) := by
    have h₀ : i.val ≠ e 0 := fun h ↦ i.property ⟨0, h.symm⟩
    have h₁ : i.val ≠ e 1 := fun h ↦ i.property ⟨1, h.symm⟩
    simp [π, k, exchangePlaneIndexEquiv_right, Equiv.swap_apply_def, h₀, h₁]
  have hpre (u : Fin 2 ⊕ Fin 2) :
      (Equiv.sumCongr π.symm π.symm)
          ((Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm (.inl u))) =
        (Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm
          (.inl ((Equiv.sumCongr π₂.symm π₂.symm) u))) := by
    cases u with
    | inl u => exact congrArg Sum.inl (hleft u)
    | inr u => exact congrArg Sum.inr (hleft u)
  have hpost (u : C ⊕ C) :
      (Equiv.sumCongr π.symm π.symm)
          ((Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm (.inr u))) =
        (Equiv.sumCongr k k) ((Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm (.inr u)) := by
    cases u with
    | inl u => exact congrArg Sum.inl (hright u)
    | inr u => exact congrArg Sum.inr (hright u)
  let reindex := (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm).trans
    (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr k k))
  let Eidx := (Equiv.sumSumSumComm (Fin 2) C (Fin 2) C).symm.trans (Equiv.sumCongr k k)
  let P₂ := endQuaternionMatrix 2 (endQuaternionPermutation π₂)
  let P := endQuaternionMatrix s (endQuaternionPermutation π)
  apply Subtype.ext
  change reindex (Matrix.fromBlocks P₂ 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) ℂ)) = P
  have hEntry (i j : (Fin 2 ⊕ Fin 2) ⊕ (C ⊕ C)) :
      reindex.symm P i j = P (Eidx i) (Eidx j) := rfl
  have hEq : Matrix.fromBlocks P₂ 0 0 (1 : Matrix (C ⊕ C) (C ⊕ C) ℂ) = reindex.symm P := by
    ext (u | u) (v | v) <;> rw [hEntry] <;> dsimp only [P] <;> rw [hNativePermutationEntry π]
    · change P₂ u v = (Pi.single (Eidx (.inl v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
        ((Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)))
      rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)) =
        Eidx (.inl ((Equiv.sumCongr π₂.symm π₂.symm) u)) from hpre u]
      dsimp only [P₂]
      rw [hNativePermutationEntry]
      simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inl.injEq]
    · change (0 : ℂ) = (Pi.single (Eidx (.inr v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
        ((Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)))
      rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inl u)) =
        Eidx (.inl ((Equiv.sumCongr π₂.symm π₂.symm) u)) from hpre u]
      simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inl_ne_inr, if_false]
    · change (0 : ℂ) = (Pi.single (Eidx (.inl v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
        ((Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)))
      rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)) = Eidx (.inr u) from hpost u]
      simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inr_ne_inl, if_false]
    · change (1 : Matrix (C ⊕ C) (C ⊕ C) ℂ) u v = (Pi.single (Eidx (.inr v)) (1 : ℂ) : Fin s ⊕ Fin s → ℂ)
        ((Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)))
      rw [show (Equiv.sumCongr π.symm π.symm) (Eidx (.inr u)) = Eidx (.inr u) from hpost u]
      simp only [Pi.single_apply, Eidx.injective.eq_iff, Sum.inr.injEq, Matrix.one_apply]
  exact (congrArg reindex hEq).trans (reindex.apply_symm_apply P)

end ClassicalFPP.SectionFive.Chamber
