import ClassicalFPP.SectionFourContentLeviProductCoordinates

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A" => compactLeviCoordinateAlgebra p (c₁)
local notation "B" => compactLeviCoordinateAlgebra q (c₂)
local notation "L" => compactLeviCoordinateAlgebra n c
local notation "T" => A ⊗[ℝ] B
local notation "U" => ℂ ⊗[ℝ] T
local notation "V" => ℂ ⊗[ℝ] L

variable (hsep : ∀ (i : Fin p) (j : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))

include hsep

local notation "Φ" => compactLeviProductComplexHopfEquiv c e hsep

omit hsep

variable (r : ℕ) (s : Fin r → ℝ)
local notation "Q" => originalGradedLeviPair r s
local notation "B₀" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r s

/-- Matrix entries of the infinitesimal inclusion are the derivatives
of the original defining coefficients. -/
theorem originalGradedLevi_inclusion_definingMatrix (D : AlgebraicGroupLieAlgebra ℂ B₀) :
    (symplecticComplexification ((Q).inclusion D).val).val =
      (compactLeviComplexDefiningMatrix r s).map (tangentFunctional B₀ D) := by
  let d := coordinateTangentMap (compactLeviComplexRestriction r s) D
  change (symplecticComplexification (compactOriginalTangentInclusion r d)).val = _
  rw [compactOriginalTangentInclusion]
  change (symplecticComplexification (symplecticComplexification.symm
    (compactDefiningSymplecticLieHom r d))).val = _
  rw [LieEquiv.apply_symm_apply]
  change compactDefiningMatrixLieHom r d = _
  rw [compactDefiningMatrixLieHom_apply, compactLeviComplexDefiningMatrix_restriction]
  ext i j
  change tangentFunctional _ d
      (rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation r) i j) = _
  rw [compactSymplecticDefiningRepresentation_coefficients]
  exact LinearMap.congr_fun (coordinateTangentMap_functional
    (compactLeviComplexRestriction r s) D) _

private def actualLeviDefiningPair : PairModule (Q) :=
  PairModule.inflate (originalGradedLevi r s).incl rfl
    (originalGradedLeviPair_adjoint r s) (originalCompactLeviDefiningPairModule r s)

/-- On the original defining representation, the compact adjoint action
is conjugation by the corresponding invertible defining matrix. -/
theorem originalGradedLevi_adjoint_definingMatrix (k : WithConv (B₀ →ₐ[ℂ] ℂ))
    (Z : originalGradedLevi r s) :
    (symplecticComplexification (atPoint k.ofConv (Q).adjoint Z).val).val =
      (compactLeviComplexDefiningMatrix r s).map k.ofConv *
        (symplecticComplexification Z.val).val *
        (compactLeviComplexDefiningMatrix r s).map (k⁻¹).ofConv := by
  let Y := actualLeviDefiningPair r s
  have h : atPoint k.ofConv Y.coaction * Y.action Z * atPoint (k⁻¹).ofConv Y.coaction =
      Y.action (atPoint k.ofConv (Q).adjoint Z) := by
    apply LinearMap.ext
    intro v
    change atPoint k.ofConv Y.coaction (Y.action Z (atPoint (k⁻¹).ofConv Y.coaction v)) = _
    rw [Y.atPoint_action, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  let E : Module.End ℂ Y.V ≃ₐ[ℂ] Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
    LinearMap.toMatrixAlgEquiv'
  have h' := congrArg E h
  rw [map_mul, map_mul] at h'
  have hA (Z : originalGradedLevi r s) :
      E (Y.action Z) = (symplecticComplexification Z.val).val :=
    originalCompactLeviDefiningPairModule_action r s Z.val
  have hK (f : B₀ →ₐ[ℂ] ℂ) :
      E (atPoint f Y.coaction) = (compactLeviComplexDefiningMatrix r s).map f :=
    originalCompactLeviDefiningPairModule_compact r s f
  rw [hA, hA, hK, hK] at h'
  exact h'.symm

local notation "P" => originalGradedLeviPair n c
local notation "P₁" => originalGradedLeviPair p (c₁)
local notation "P₂" => originalGradedLeviPair q (c₂)
local notation "Pprod" => productAlgebraicPair (P₁) (P₂)

include hsep

/-- The compact tangent map whose direction is opposite to the
coordinate-algebra equivalence. -/
abbrev compactLeviProductTangentMap :
    AlgebraicGroupLieAlgebra ℂ U →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ V :=
  @coordinateTangentMap V U _ _ _ _ (Φ).toBialgHom

omit hsep in
private abbrev leftProductTangent :
    AlgebraicGroupLieAlgebra ℂ U →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A) :=
  @coordinateTangentMap (ℂ ⊗[ℝ] A) U _ _ _ _ (productCoordinateInl A B)

omit hsep in
private abbrev rightProductTangent :
    AlgebraicGroupLieAlgebra ℂ U →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) :=
  @coordinateTangentMap (ℂ ⊗[ℝ] B) U _ _ _ _ (productCoordinateInr A B)

/-- The compact tangent inclusion for the original Levi agrees with the
two factor inclusions under the two product coordinates. -/
theorem originalGradedLevi_product_inclusion (D : AlgebraicGroupLieAlgebra ℂ U) :
    contentLeviProductLieJoin c e ((Pprod).inclusion D) =
      (P).inclusion (compactLeviProductTangentMap c e hsep D) := by
  apply Subtype.ext
  apply symplecticComplexification.injective
  apply Subtype.ext
  apply (compactLeviProductMatrixReindex e ℂ).injective
  have h :=
    congrArg (fun M : Matrix ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q))
      ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q)) U ↦ Matrix.map M (tangentFunctional U D))
      (compactLeviProductComplexHopfEquiv_matrix c e hsep)
  have hz₁ : (0 : Matrix (Fin p ⊕ Fin p) (Fin q ⊕ Fin q) U).map
      (tangentFunctional U D) = 0 := Matrix.map_zero _ (map_zero _)
  have hz₂ : (0 : Matrix (Fin q ⊕ Fin q) (Fin p ⊕ Fin p) U).map
      (tangentFunctional U D) = 0 := Matrix.map_zero _ (map_zero _)
  rw [Matrix.fromBlocks_map, hz₁, hz₂] at h
  have hmain :
      ((compactLeviComplexDefiningMatrix n c).map Φ).map (tangentFunctional U D) =
          (compactLeviComplexDefiningMatrix n c).map
            (tangentFunctional V (compactLeviProductTangentMap c e hsep D)) := by
    ext i j
    exact (LinearMap.congr_fun (@coordinateTangentMap_functional V U _ _ _ _ (Φ).toBialgHom D)
      (compactLeviComplexDefiningMatrix n c i j)).symm
  have htop :
      ((compactLeviComplexDefiningMatrix p (c₁)).map (productCoordinateInl A B)).map
          (tangentFunctional U D) =
        (compactLeviComplexDefiningMatrix p (c₁)).map
          (tangentFunctional _ (leftProductTangent c e D)) := by
    ext i j
    exact (LinearMap.congr_fun
      (@coordinateTangentMap_functional (ℂ ⊗[ℝ] A) U _ _ _ _ (productCoordinateInl A B) D)
      (compactLeviComplexDefiningMatrix p (c₁) i j)).symm
  have hbot :
      ((compactLeviComplexDefiningMatrix q (c₂)).map (productCoordinateInr A B)).map
          (tangentFunctional U D) =
        (compactLeviComplexDefiningMatrix q (c₂)).map
          (tangentFunctional _ (rightProductTangent c e D)) := by
    ext i j
    exact (LinearMap.congr_fun
      (@coordinateTangentMap_functional (ℂ ⊗[ℝ] B) U _ _ _ _ (productCoordinateInr A B) D)
      (compactLeviComplexDefiningMatrix q (c₂) i j)).symm
  have h' : compactLeviProductMatrixReindex e ℂ
      (((compactLeviComplexDefiningMatrix n c).map Φ).map (tangentFunctional U D)) = _ := h
  rw [hmain, htop, hbot] at h'
  change compactLeviProductMatrixReindex e ℂ
    (contentLeviMatrix (contentLeviProductLieJoin c e ((Pprod).inclusion D))) =
    compactLeviProductMatrixReindex e ℂ
      ((symplecticComplexification ((P).inclusion (compactLeviProductTangentMap c e hsep D)).val).val)
  let E := compactLeviProductMatrixReindex e ℂ
  let Y := (Pprod).inclusion D
  have hL : E (contentLeviMatrix (contentLeviProductLieJoin c e Y)) =
      Matrix.fromBlocks (contentLeviMatrix Y.1) 0 0 (contentLeviMatrix Y.2) :=
    (congrArg E (contentLeviProductLieJoin_matrix c e Y)).trans (E.apply_symm_apply _)
  have hR := originalGradedLevi_inclusion_definingMatrix n c (compactLeviProductTangentMap c e hsep D)
  have h₁ := originalGradedLevi_inclusion_definingMatrix p (c₁) (leftProductTangent c e D)
  have h₂ := originalGradedLevi_inclusion_definingMatrix q (c₂) (rightProductTangent c e D)
  refine hL.trans ((congrArg₂ (fun M N ↦ Matrix.fromBlocks M 0 0 N) h₁ h₂).trans (h'.symm.trans ?_))
  exact congrArg (compactLeviProductMatrixReindex e ℂ) hR.symm

omit hsep in
private theorem point_action_product {R M N : Type*}
    [CommRing R] [Bialgebra ℂ R] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (d : TauCeti.Comodule ℂ R M) (d' : TauCeti.Comodule ℂ R N)
    (k : R →ₐ[ℂ] ℂ) (z : M × N) :
    atPoint k (RationalComodule.product d d') z = (atPoint k d z.1, atPoint k d' z.2) := by
  letI := d
  letI := d'
  letI := RationalComodule.product d d'
  apply Prod.ext
  · exact (atPoint_natural k (productFst d d').toLinearMap (productFst d d').map_coact z).symm
  · exact (atPoint_natural k (productSnd d d').toLinearMap (productSnd d d').map_coact z).symm

universe u

omit hsep in
private theorem product_adjoint_atPoint
    {R S g h : Type u} [CommRing R] [HopfAlgebra ℝ R] [CommRing S] [HopfAlgebra ℝ S]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (Qleft : AlgebraicPair (ℂ ⊗[ℝ] R) g) (Qright : AlgebraicPair (ℂ ⊗[ℝ] S) h)
    (f : (ℂ ⊗[ℝ] (R ⊗[ℝ] S)) →ₐ[ℂ] ℂ) (Z : g × h) :
    @atPoint (ℂ ⊗[ℝ] (R ⊗[ℝ] S)) (g × h) _ _ _ _ f
      (productAlgebraicPair (A₁ := R) (A₂ := S) Qleft Qright).adjoint Z =
      (atPoint (f.comp (productCoordinateInl R S).toAlgHom) Qleft.adjoint Z.1,
        atPoint (f.comp (productCoordinateInr R S).toAlgHom) Qright.adjoint Z.2) := by
  let co₁ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (R ⊗[ℝ] S)) g :=
    letI := Qleft.adjoint
    Corestrict (productCoordinateInl R S).toCoalgHom
  let co₂ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (R ⊗[ℝ] S)) h :=
    letI := Qright.adjoint
    Corestrict (productCoordinateInr R S).toCoalgHom
  let U' := ℂ ⊗[ℝ] (R ⊗[ℝ] S)
  let bialg : Bialgebra ℂ U' := inferInstanceAs (Bialgebra ℂ (ℂ ⊗[ℝ] (R ⊗[ℝ] S)))
  have hprod := @point_action_product U' g h _ bialg _ _ _ _ co₁ co₂ f Z
  change @atPoint U' (g × h) _ bialg _ _ f (RationalComodule.product co₁ co₂) Z = _
  refine hprod.trans ?_
  apply Prod.ext
  · change LinearMap.tensorComponent f.toLinearMap
      (TensorProduct.map LinearMap.id (productCoordinateInl R S).toCoalgHom.toLinearMap
        (Qleft.adjoint.coact Z.1)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  · change LinearMap.tensorComponent f.toLinearMap
      (TensorProduct.map LinearMap.id (productCoordinateInr R S).toCoalgHom.toLinearMap
        (Qright.adjoint.coact Z.2)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl

private theorem product_complexPoint_matrix (k : U →ₐ[ℂ] ℂ) :
    compactLeviProductMatrixReindex e ℂ
        ((compactLeviComplexDefiningMatrix n c).map (k.comp (Φ).toAlgEquiv.toAlgHom)) =
      Matrix.fromBlocks
        ((compactLeviComplexDefiningMatrix p (c₁)).map (k.comp (productCoordinateInl A B).toAlgHom)) 0 0
        ((compactLeviComplexDefiningMatrix q (c₂)).map (k.comp (productCoordinateInr A B).toAlgHom)) := by
  have hm := congrArg (fun M : Matrix ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q))
    ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q)) U ↦ Matrix.map M k)
      (compactLeviProductComplexHopfEquiv_matrix c e hsep)
  simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)] at hm
  exact hm

omit hsep in
private def compactPointPullback {S R : Type*} [CommRing S] [HopfAlgebra ℂ S]
    [CommRing R] [HopfAlgebra ℂ R] (f : S →ₐc[ℂ] R) :
    WithConv (R →ₐ[ℂ] ℂ) →* WithConv (S →ₐ[ℂ] ℂ) where
  toFun k := toConv (k.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext x
    change (1 : WithConv (R →ₐ[ℂ] ℂ)) (f x) = (1 : WithConv (S →ₐ[ℂ] ℂ)) x
    rw [AlgHom.convOne_apply, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply f]
  map_mul' k l := by
    apply WithConv.ofConv_injective
    exact AlgHom.convMul_comp_bialgHom_distrib k l f

/-- The product coordinates intertwine the original compact adjoint
action at every complex algebraic point. -/
theorem originalGradedLevi_product_adjoint_atPoint (k : WithConv (U →ₐ[ℂ] ℂ))
    (Z : originalGradedLevi p (c₁) × originalGradedLevi q (c₂)) :
    contentLeviProductLieJoin c e (atPoint k.ofConv (Pprod).adjoint Z) =
      atPoint (k.ofConv.comp (Φ).toAlgEquiv.toAlgHom) (P).adjoint (contentLeviProductLieJoin c e Z) := by
  let φ : WithConv (U →ₐ[ℂ] ℂ) →* WithConv (V →ₐ[ℂ] ℂ) :=
    @compactPointPullback V U _ _ _ _ (Φ).toBialgHom
  let l : WithConv (U →ₐ[ℂ] ℂ) →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) :=
    @compactPointPullback (ℂ ⊗[ℝ] A) U _ _ _ _ (productCoordinateInl A B)
  let r : WithConv (U →ₐ[ℂ] ℂ) →* WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) :=
    @compactPointPullback (ℂ ⊗[ℝ] B) U _ _ _ _ (productCoordinateInr A B)
  apply Subtype.ext
  apply symplecticComplexification.injective
  apply Subtype.ext
  apply (compactLeviProductMatrixReindex e ℂ).injective
  change compactLeviProductMatrixReindex e ℂ
    (contentLeviMatrix (contentLeviProductLieJoin c e (atPoint k.ofConv (Pprod).adjoint Z))) =
    compactLeviProductMatrixReindex e ℂ
      (contentLeviMatrix (atPoint (k.ofConv.comp (Φ).toAlgEquiv.toAlgHom) (P).adjoint
        (contentLeviProductLieJoin c e Z)))
  rw [contentLeviProductLieJoin_matrix c e, AlgEquiv.apply_symm_apply,
    product_adjoint_atPoint (P₁) (P₂) k.ofConv Z]
  have hφ : (φ k).ofConv = k.ofConv.comp (Φ).toAlgEquiv.toAlgHom := rfl
  change _ = compactLeviProductMatrixReindex e ℂ
    ((symplecticComplexification (atPoint (k.ofConv.comp (Φ).toAlgEquiv.toAlgHom)
      (P).adjoint (contentLeviProductLieJoin c e Z)).val).val)
  rw [← hφ, originalGradedLevi_adjoint_definingMatrix]
  change _ = compactLeviProductMatrixReindex e ℂ
    ((compactLeviComplexDefiningMatrix n c).map (φ k).ofConv *
      contentLeviMatrix (contentLeviProductLieJoin c e Z) *
      (compactLeviComplexDefiningMatrix n c).map ((φ k)⁻¹).ofConv)
  rw [contentLeviProductLieJoin_matrix c e]
  simp only [map_mul (compactLeviProductMatrixReindex e ℂ), AlgEquiv.apply_symm_apply]
  have hi : ((φ k)⁻¹).ofConv = (k⁻¹).ofConv.comp (Φ).toAlgEquiv.toAlgHom :=
    congrArg WithConv.ofConv (map_inv φ k).symm
  rw [hφ, hi, product_complexPoint_matrix, product_complexPoint_matrix]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hl : ((l k)⁻¹).ofConv = (k⁻¹).ofConv.comp (productCoordinateInl A B).toAlgHom :=
    congrArg WithConv.ofConv (map_inv l k).symm
  have hr : ((r k)⁻¹).ofConv = (k⁻¹).ofConv.comp (productCoordinateInr A B).toAlgHom :=
    congrArg WithConv.ofConv (map_inv r k).symm
  change Matrix.fromBlocks
    ((symplecticComplexification (atPoint (l k).ofConv (P₁).adjoint Z.1).val).val) 0 0
    ((symplecticComplexification (atPoint (r k).ofConv (P₂).adjoint Z.2).val).val) = _
  rw [originalGradedLevi_adjoint_definingMatrix, originalGradedLevi_adjoint_definingMatrix, hl, hr]
  rfl

end ClassicalFPP.SectionFour
