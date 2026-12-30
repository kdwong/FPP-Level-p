import ClassicalFPP.SectionSixBorelCharacterTangent

/-! Rational adjoint invariance of the full normalized inducing
character on the actual unitary Borel pair. -/

noncomputable section
open Matrix Module WithConv ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
universe u

private theorem pairLieInclusion_point {A h l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
    {Q : GKCoordinates A h} [Q.Presentation] {R : GKCoordinates A l} [R.Presentation] (j : h →ₗ⁅ℂ⁆ l)
    (hj : UnitaryMatrixCoordinates.PairLieInclusion Q R j) (k : A →ₐ[ℂ] ℂ) (X : h) :
    j (atPoint k Q.adjoint X) = atPoint k R.adjoint (j X) := by
  apply Eq.symm
  apply atPoint_natural k j.toLinearMap _ X
  simpa only [LinearMap.rTensor_def] using hj.2

private theorem pairCompactRestriction_point {A B h : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing h] [LieAlgebra ℂ h] {Q : GKCoordinates A h} [Q.Presentation] {R : GKCoordinates B h} [R.Presentation]
    (r : A →ₐc[ℂ] B) (hr : UnitaryMatrixCoordinates.PairCompactRestriction Q R r)
    (k : B →ₐ[ℂ] ℂ) (X : h) :
    atPoint k R.adjoint X = atPoint (k.comp r.toAlgHom) Q.adjoint X := by
  letI := Q.adjoint
  have he : R.adjoint.coact X = TensorProduct.map LinearMap.id r.toAlgHom.toLinearMap (Q.adjoint.coact X) := by
    rw [hr.2, TauCeti.Comodule.corestrict_coact_apply]
    rfl
  change LinearMap.tensorComponent k.toLinearMap (R.adjoint.coact X) = _
  rw [he, LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)
local notation "M" => UnitaryMatrixLie p q

theorem unitaryBorel_original_adjoint_point (k : D →ₐ[ℂ] ℂ) (X : Q.borel) :
    ((atPoint k Q.borelPair.adjoint X : Q.borel) : g) =
      atPoint (k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom) P.adjoint (X : g) := by
  calc
    _ = ((atPoint k Q.splitLeviPair.adjoint ((LieSubalgebra.inclusion Q.borel_le) X) : Q.levi) : g) :=
      congrArg (fun Y : Q.levi ↦ (Y : g))
        (pairLieInclusion_point (LieSubalgebra.inclusion Q.borel_le) Q.borel_inclusion k X)
    _ = ((atPoint (k.comp Q.cartanRestriction.toAlgHom) Q.leviPair.adjoint
        ((LieSubalgebra.inclusion Q.borel_le) X) : Q.levi) : g) :=
      congrArg (fun Y : Q.levi ↦ (Y : g))
        (pairCompactRestriction_point Q.cartanRestriction Q.split_restriction k _)
    _ = atPoint (k.comp Q.cartanRestriction.toAlgHom) Q.ambientPair.adjoint (X : g) :=
      pairLieInclusion_point Q.levi.incl Q.levi_inclusion _ _
    _ = _ := pairCompactRestriction_point Q.restriction Q.ambient_restriction _ _

theorem unitarySplitBorelMatrix_point (k : D →ₐ[ℂ] ℂ) (X : Q.borel) :
    unitarySplitBorelMatrix Q (atPoint k Q.borelPair.adjoint X) =
      unitaryBorelCompactPointMatrix Q (toConv k) * unitarySplitBorelMatrix Q X *
        unitaryBorelCompactPointMatrix Q ((toConv k)⁻¹) := by
  let f := k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom
  have hC := C.adjoint (toConv f) (X : g)
  have hS : (Q.splitBasis : M) * (Q.splitBasis⁻¹ : M) = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
  have hconj (U V : M) :
      ((Q.splitBasis⁻¹ : M) * U * (Q.splitBasis : M)) *
        ((Q.splitBasis⁻¹ : M) * V * (Q.splitBasis : M)) =
      (Q.splitBasis⁻¹ : M) * (U * V) * (Q.splitBasis : M) := by
    calc
      _ = (Q.splitBasis⁻¹ : M) * U *
        ((Q.splitBasis : M) * (Q.splitBasis⁻¹ : M)) * V * (Q.splitBasis : M) := by simp only [mul_assoc]
      _ = _ := by rw [hS, mul_one]; simp only [mul_assoc]
  have hmatrix (l : WithConv (D →ₐ[ℂ] ℂ)) : unitaryBorelCompactPointMatrix Q l =
      (Q.splitBasis⁻¹ : M) * unitaryBlockDiagonal
        ((C.compact.points (unitaryBorelCompactPointMap Q l)).1 : Matrix (Fin p) (Fin p) ℂ)
        ((C.compact.points (unitaryBorelCompactPointMap Q l)).2 : Matrix (Fin q) (Fin q) ℂ) *
      (Q.splitBasis : M) := rfl
  have hinv : C.compact.points (unitaryBorelCompactPointMap Q ((toConv k)⁻¹)) =
      (C.compact.points (unitaryBorelCompactPointMap Q (toConv k)))⁻¹ := by rw [map_inv, map_inv]
  change (Q.splitBasis⁻¹ : M) * C.lie ((atPoint k Q.borelPair.adjoint X : Q.borel) : g) *
    (Q.splitBasis : M) = _
  rw [unitaryBorel_original_adjoint_point, hC, hmatrix, hmatrix, hinv]
  simp only [Prod.fst_inv, Prod.snd_inv, Matrix.GeneralLinearGroup.coe_inv]
  change (Q.splitBasis⁻¹ : M) * (_ * C.lie (X : g) * _) * (Q.splitBasis : M) =
    ((Q.splitBasis⁻¹ : M) * _ * (Q.splitBasis : M)) *
      ((Q.splitBasis⁻¹ : M) * C.lie (X : g) * (Q.splitBasis : M)) *
        ((Q.splitBasis⁻¹ : M) * _ * (Q.splitBasis : M))
  rw [hconj, hconj]
  rfl

/-- The original compact Cartan action preserves each diagonal entry
of the actual Borel representation in split coordinates. -/
theorem unitarySplitBorelDiagonal_point (k : D →ₐ[ℂ] ℂ) (X : Q.borel) (i : Fin (p + q)) :
    unitarySplitBorelMatrix Q (atPoint k Q.borelPair.adjoint X) i i = unitarySplitBorelMatrix Q X i i := by
  have hc := congrArg (fun T : M ↦ T i i)
    (map_mul (unitaryBorelCompactPointMatrix Q) (toConv k) ((toConv k)⁻¹))
  rw [mul_inv_cancel, map_one] at hc
  simp only [unitaryBorelCompactPointMatrix_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hc
  rw [unitarySplitBorelMatrix_point, unitaryBorelCompactPointMatrix_diagonal,
    unitaryBorelCompactPointMatrix_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    _ = unitarySplitBorelMatrix Q X i i *
      (unitaryInducingCartanCoordinate Q k i * unitaryInducingCartanCoordinate Q ((toConv k)⁻¹).ofConv i) := by ring
    _ = _ := by rw [← hc, mul_one]

theorem unitaryNormalizedBorelDifferential_point (k : D →ₐ[ℂ] ℂ) (X : Q.borel) :
    unitaryNormalizedBorelDifferential Q (atPoint k Q.borelPair.adjoint X) =
      unitaryNormalizedBorelDifferential Q X := by
  simp only [unitaryNormalizedBorelDifferential_apply]
  change (∑ i, _ * unitarySplitBorelMatrix Q (atPoint k Q.borelPair.adjoint X) i i) =
    ∑ i, _ * unitarySplitBorelMatrix Q X i i
  simp only [unitarySplitBorelDiagonal_point]

theorem unitaryNormalizedBorelDifferential_rational (hD : AlgebraicPointsSeparate D) (X : Q.borel) :
    (unitaryNormalizedBorelDifferential Q).toLinearMap.rTensor D (Q.borelPair.adjoint.coact X) =
      unitaryNormalizedBorelDifferential Q X ⊗ₜ[ℂ] (1 : D) := by
  apply tensor_eq_of_algebraicPoints hD
  intro k
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id,
    LinearMap.tensorComponent_tmul]
  simp only [AlgHom.toLinearMap_apply, map_one, one_smul]
  exact unitaryNormalizedBorelDifferential_point Q k X

/-- The rational compact character and normalized differential form an
actual character of the original inducing algebraic pair. -/
def unitaryBorelInducingPairCharacter (hD : AlgebraicPointsSeparate D) (hd : d.IsValid)
    (a : Fin (p + q) → ℤ) (ha : HasUnitaryCompactExponents Q.order a) : PairCharacter Q.borelPair where
  value := unitaryBorelCompactCharacter Q hD a
  differential := unitaryNormalizedBorelDifferential Q
  adjoint := unitaryNormalizedBorelDifferential_rational Q hD
  tangent := unitaryBorelCompactCharacter_normalized_tangent Q hD hd a ha

end ClassicalFPP.SectionSix
