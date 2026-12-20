import ClassicalFPP.SectionFourCentralOrdinaryPlaneDegrees

/-! The line parities in the actual determinant-twisted exterior tensor. -/

noncomputable section

open Matrix Module ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "B" => centralOrdinaryIsotropicBasis s hs
local notation "axis" => fun q : Line ↦ (centralOrdinaryLineAxis s hs q).val

/-- Changing the sign on one unpaired line acts by minus one on that
defining basis vector and fixes every other defining basis vector. -/
theorem centralOrdinaryIsotropicBasis_singleLineSign
    (q : Line) (x : O →ₐ[ℂ] ℂ)
    (hx : ∀ i, x.comp ((γ) i).toAlgHom = planeOrthogonalDiagonalPoint 1)
    (hℓ : ∀ p : Line, x (centralOrdinaryLineCharacter s hs p : O) = if p = q then -1 else 1)
    (i : Fin n) :
    atPoint (x.comp (φ).toAlgHom) (centralNativeCompactDefining n) ((B) i) =
      (if i = (axis) q then (-1 : ℂ) else 1) • (B) i := by
  let V := centralNativeCompactDefining n
  let D := corestrictRationalComodule (φ).toCoalgHom V
  rw [← pairCoordinate_corestrict_atPoint (φ) V x]
  let r := centralSplitAxis s hs i
  by_cases hr : r.val < s
  · let j : Fin s := ⟨r.val, hr⟩
    let e := centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs j) j.isLt
    let a : {a : Fin n // centralSplitAxis s hs a = centralOrdinaryPairedAxis s hs j} := ⟨i, Fin.ext rfl⟩
    let t := e.symm a
    have hi : (e t).val = i := congrArg Subtype.val (e.apply_symm_apply a)
    have hne : i ≠ (axis) q := by
      intro h
      have he : r = q.val := (congrArg (centralSplitAxis s hs) h).trans
        (centralOrdinaryLineAxis s hs q).prop
      exact (Nat.not_lt_of_ge q.prop) (he ▸ hr)
    rw [if_neg hne, one_smul, ← hi]
    have hc (u t : Fin 2) : x ((γ) j (planeOrthogonalGenericMatrix u t)) =
        planeOrthogonalDiagonalMatrix 1 u t := by
      exact (DFunLike.congr_fun (hx j) (planeOrthogonalGenericMatrix u t)).trans
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M u t) (planeOrthogonalDiagonalPoint_matrix 1))
    change LinearMap.tensorComponent x.toLinearMap (D.coact ((B) (e t).val)) = _
    rw [centralOrdinaryIsotropicBasis_plane_coaction s hs (centralOrdinaryPairedAxis s hs j) j.isLt t,
      Fin.sum_univ_two]
    change x ((γ) j (planeOrthogonalGenericMatrix 0 t)) • (B) (e 0).val +
      x ((γ) j (planeOrthogonalGenericMatrix 1 t)) • (B) (e 1).val = _
    rw [hc 0 t, hc 1 t]
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with ht | ht <;> rw [ht] <;> simp [planeOrthogonalDiagonalMatrix]
  · let q₀ : Line := ⟨r, Nat.le_of_not_gt hr⟩
    have hi : (axis) q₀ = i :=
      (congrArg Subtype.val (centralOrdinaryLineAxis_unique s hs q₀ ⟨i, rfl⟩)).symm
    rw [← hi]
    change LinearMap.tensorComponent x.toLinearMap (D.coact ((B) ((centralOrdinaryLineAxis s hs q₀).val))) = _
    rw [centralOrdinaryIsotropicBasis_line_coaction s hs q₀]
    have he : (axis) q₀ = (axis) q ↔ q₀ = q :=
      ⟨fun h ↦ Subtype.ext (Fin.ext (congrArg (fun t : Fin n ↦ t.val) h)), congrArg (axis)⟩
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, hℓ, he]

private theorem centralOrdinarySingleLineSign_inverseDet
    (q : Line) (x : O →ₐ[ℂ] ℂ)
    (hx : ∀ i, x.comp ((γ) i).toAlgHom = planeOrthogonalDiagonalPoint 1)
    (hℓ : ∀ p : Line, x (centralOrdinaryLineCharacter s hs p : O) = if p = q then -1 else 1) :
    (x.comp (φ).toAlgHom) ((centralNativeDeterminant n)⁻¹ :
      GroupLike ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) = -1 := by
  let p := x.comp (φ).toAlgHom
  let ε (i : Fin n) : ℂ := if i = (axis) q then -1 else 1
  let T := atPoint p (centralNativeCompactDefining n)
  have hT (i : Fin n) : T ((B) i) = ε i • (B) i :=
    centralOrdinaryIsotropicBasis_singleLineSign hs q x hx hℓ i
  have hm : LinearMap.toMatrix (B) (B) T = Matrix.diagonal ε := by
    ext i j
    rw [LinearMap.toMatrix_apply, hT, map_smul]
    by_cases hij : i = j
    · subst j
      simp [Basis.repr_self]
    · simp [Basis.repr_self, hij]
  have hdet : T.det = -1 := by
    rw [← LinearMap.det_toMatrix (B), hm, Matrix.det_diagonal]
    simp only [ε, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have hχ := centralNativeDetInverse_mul_det p
  change p ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ _) * T.det = 1 at hχ
  rw [hdet, mul_neg, mul_one] at hχ
  exact neg_eq_iff_eq_neg.mp hχ

/-- The sign change on an unpaired line has exponent equal to the
number of occurrences of its axis in the two exterior columns plus one,
the contribution from the inverse determinant. -/
theorem centralOrdinaryExteriorTensor_singleLineSign {a b : ℕ}
    (q : Line) (x : O →ₐ[ℂ] ℂ)
    (hx : ∀ i, x.comp ((γ) i).toAlgHom = planeOrthogonalDiagonalPoint 1)
    (hℓ : ∀ p : Line, x (centralOrdinaryLineCharacter s hs p : O) = if p = q then -1 else 1)
    (Q : Set.powersetCard (Fin n) a × Set.powersetCard (Fin n) b) :
    let C := corestrictRationalComodule (φ).toCoalgHom (centralNativeExteriorTensorDetInverse n a b)
    let w := ((B).exteriorPower a).tensorProduct ((B).exteriorPower b)
    let d (S : Finset (Fin n)) : ℕ := if (axis) q ∈ S then 1 else 0
    atPoint x C (w Q) = (-1 : ℂ) ^ (1 + d Q.1.val + d Q.2.val) • w Q := by
  intro C w d
  let p := x.comp (φ).toAlgHom
  let ε (i : Fin n) : ℂ := if i = (axis) q then -1 else 1
  have hT (i : Fin n) : atPoint p (centralNativeCompactDefining n) ((B) i) = ε i • (B) i :=
    centralOrdinaryIsotropicBasis_singleLineSign hs q x hx hℓ i
  have hprod (S : Finset (Fin n)) : (∏ i ∈ S, ε i) = (-1 : ℂ) ^ d S := by
    simp only [ε, d, Finset.prod_ite_eq']
    split_ifs <;> simp
  have hχ := centralOrdinarySingleLineSign_inverseDet hs q x hx hℓ
  rw [pairCoordinate_corestrict_atPoint (φ)]
  rw [exteriorTensorDetInverse_atPoint_basis_smul (B) p ε hT Q]
  change (p ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ _) *
    (∏ j ∈ Q.1.val, ε j) * (∏ j ∈ Q.2.val, ε j)) • w Q = _
  rw [hχ, hprod Q.1.val, hprod Q.2.val]
  simp only [_root_.pow_add, pow_one]

end ClassicalFPP.SectionFour
