import ClassicalFPP.SectionFourCentralOrdinaryExtremalCoordinate
import ClassicalFPP.SectionFourSignNestedCoordinate
import ClassicalFPP.SectionFourSignExteriorDuality
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The plane degrees of all ordinary exterior monomials. -/

noncomputable section

open Matrix Module ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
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

/-- The index of a defining isotropic vector on a paired plane. -/
abbrev centralOrdinaryIsotropicAxis (k : Fin s) (t : Fin 2) : Fin n :=
  (centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs k) k.isLt t).val

theorem centralOrdinaryIsotropicAxis_injective (k : Fin s) :
    Function.Injective (centralOrdinaryIsotropicAxis hs k) := fun _ _ h ↦
  (centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs k) k.isLt).injective (Subtype.ext h)

/-- The degree of a defining basis vector in the positive plane direction. -/
def centralOrdinaryPlaneDegree (k : Fin s) (i : Fin n) : ℤ :=
  (if i = centralOrdinaryIsotropicAxis hs k 0 then 1 else 0) -
    (if i = centralOrdinaryIsotropicAxis hs k 1 then 1 else 0)

local notation "ι" => centralOrdinaryIsotropicAxis hs

/-- A diagonal point on one plane acts on the defining isotropic basis
with degrees one and minus one on that plane and zero on the other axes. -/
theorem centralOrdinaryIsotropicBasis_singlePlaneDegree
    (k : Fin s) (x : O →ₐ[ℂ] ℂ)
    (hx : ∀ i, x.comp ((γ) i).toAlgHom = planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal i k))
    (hℓ : ∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = 1) (i : Fin n) :
    atPoint (x.comp (φ).toAlgHom) (centralNativeCompactDefining n) ((B) i) =
      (2 : ℂ) ^ centralOrdinaryPlaneDegree hs k i • (B) i := by
  let x₀ := centralNativeCompactDefining n
  let d := corestrictRationalComodule (φ).toCoalgHom x₀
  rw [← pairCoordinate_corestrict_atPoint (φ) x₀ x]
  have hv (j : Fin s) (t : Fin 2) :
      atPoint x d ((B) ((ι) j t)) =
        planeOrthogonalDiagonalMatrix (centralOrdinarySinglePlaneDiagonal j k) t t • (B) ((ι) j t) := by
    have hc (u v : Fin 2) : x ((γ) j (planeOrthogonalGenericMatrix u v)) =
        planeOrthogonalDiagonalMatrix (centralOrdinarySinglePlaneDiagonal j k) u v := by
      have h := planeOrthogonalDiagonalPoint_matrix (centralOrdinarySinglePlaneDiagonal j k)
      exact (DFunLike.congr_fun (hx j) (planeOrthogonalGenericMatrix u v)).trans
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M u v) h)
    change LinearMap.tensorComponent x.toLinearMap (d.coact ((B) ((ι) j t))) = _
    rw [centralOrdinaryIsotropicBasis_plane_coaction s hs (centralOrdinaryPairedAxis s hs j) j.isLt t]
    rw [Fin.sum_univ_two]
    change x ((γ) j (planeOrthogonalGenericMatrix 0 t)) • (B) ((ι) j 0) +
      x ((γ) j (planeOrthogonalGenericMatrix 1 t)) • (B) ((ι) j 1) = _
    rw [hc 0 t, hc 1 t]
    fin_cases t <;> simp [planeOrthogonalDiagonalMatrix]
  let q := centralSplitAxis s hs i
  by_cases hq : q.val < s
  · let j : Fin s := ⟨q.val, hq⟩
    let e := centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs j) j.isLt
    let a : {a : Fin n // centralSplitAxis s hs a = centralOrdinaryPairedAxis s hs j} :=
      ⟨i, Fin.ext rfl⟩
    let t := e.symm a
    have hi : (ι) j t = i := congrArg Subtype.val (e.apply_symm_apply a)
    rw [← hi, hv]
    have ht : t = 0 ∨ t = 1 := by omega
    by_cases hj : j = k
    · rw [hj]
      have h01 : (ι) k 0 ≠ (ι) k 1 := fun h ↦ by
        have := centralOrdinaryIsotropicAxis_injective hs k h
        contradiction
      have h₀ : centralOrdinaryPlaneDegree hs k ((ι) k 0) = 1 := by
        unfold centralOrdinaryPlaneDegree
        rw [if_pos rfl, if_neg h01, sub_zero]
      have h₁ : centralOrdinaryPlaneDegree hs k ((ι) k 1) = -1 := by
        unfold centralOrdinaryPlaneDegree
        rw [if_neg (Ne.symm h01), if_pos rfl, zero_sub]
      rcases ht with ht | ht
      · rw [ht, h₀]
        norm_num [centralOrdinarySinglePlaneDiagonal, planeOrthogonalDiagonalMatrix]
      · rw [ht, h₁]
        norm_num [centralOrdinarySinglePlaneDiagonal, planeOrthogonalDiagonalMatrix, _root_.zpow_neg]
    · have he (u : Fin 2) : (ι) j t ≠ (ι) k u := by
        intro h
        have hh : centralOrdinaryPairedAxis s hs j = centralOrdinaryPairedAxis s hs k :=
          ((centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs j) j.isLt t).prop.symm.trans
            (congrArg (centralSplitAxis s hs) h)).trans
              (centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs k) k.isLt u).prop
        exact hj (Fin.ext (congrArg (fun q : Fin (n - s) ↦ q.val) hh))
      have h₀ : centralOrdinaryPlaneDegree hs k ((ι) j t) = 0 := by
        unfold centralOrdinaryPlaneDegree
        rw [if_neg (he 0), if_neg (he 1), sub_zero]
      rw [h₀, zpow_zero, one_smul, centralOrdinarySinglePlaneDiagonal, if_neg hj]
      rcases ht with ht | ht <;> rw [ht] <;> simp [planeOrthogonalDiagonalMatrix]
  · let q₀ : Line := ⟨q, Nat.le_of_not_gt hq⟩
    have hi : (centralOrdinaryLineAxis s hs q₀).val = i :=
      (congrArg Subtype.val (centralOrdinaryLineAxis_unique s hs q₀ ⟨i, rfl⟩)).symm
    have hne (t : Fin 2) : i ≠ (ι) k t := by
      intro h
      have he : q = centralOrdinaryPairedAxis s hs k :=
        (congrArg (centralSplitAxis s hs) h).trans
          (centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs k) k.isLt t).prop
      exact hq (show q.val < s from he.symm ▸ k.isLt)
    have hd : centralOrdinaryPlaneDegree hs k i = 0 := by
      unfold centralOrdinaryPlaneDegree
      rw [if_neg (hne 0), if_neg (hne 1), sub_zero]
    rw [hd, zpow_zero, one_smul, ← hi]
    change LinearMap.tensorComponent x.toLinearMap (d.coact ((B) ((centralOrdinaryLineAxis s hs q₀).val))) = _
    rw [centralOrdinaryIsotropicBasis_line_coaction s hs q₀]
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, hℓ, one_smul]

/-- Each exterior monomial has plane degree given by the difference of
the two isotropic occupancies. Both occupancies lie between zero and two. -/
theorem centralOrdinaryExteriorTensor_singlePlaneDegree {a b : ℕ}
    (k : Fin s) (x : O →ₐ[ℂ] ℂ)
    (hx : ∀ i, x.comp ((γ) i).toAlgHom = planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal i k))
    (hℓ : ∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = 1)
    (Q : Set.powersetCard (Fin n) a × Set.powersetCard (Fin n) b) :
    let C := corestrictRationalComodule (φ).toCoalgHom (centralNativeExteriorTensorDetInverse n a b)
    let w := ((B).exteriorPower a).tensorProduct ((B).exteriorPower b)
    let z : ℤ := (∑ i ∈ Q.1.val, centralOrdinaryPlaneDegree hs k i) +
      (∑ i ∈ Q.2.val, centralOrdinaryPlaneDegree hs k i)
    |z| ≤ 2 ∧ atPoint x C (w Q) = (2 : ℂ) ^ z • w Q := by
  intro C w z
  let p := x.comp (φ).toAlgHom
  let d := centralOrdinaryPlaneDegree hs k
  let T := atPoint p (centralNativeCompactDefining n)
  have hT (i : Fin n) : T ((B) i) = (2 : ℂ) ^ d i • (B) i :=
    centralOrdinaryIsotropicBasis_singlePlaneDegree hs k x hx hℓ i
  have hsum (E : Finset (Fin n)) :
      (∑ i ∈ E, d i) =
        (if (ι) k 0 ∈ E then 1 else 0) - (if (ι) k 1 ∈ E then 1 else 0) := by
    simp only [d, centralOrdinaryPlaneDegree, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hprod (E : Finset (Fin n)) :
      (∏ i ∈ E, (2 : ℂ) ^ d i) = (2 : ℂ) ^ (∑ i ∈ E, d i) := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert i E hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hm : LinearMap.toMatrix (B) (B) T = Matrix.diagonal (fun i ↦ (2 : ℂ) ^ d i) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hT, map_smul]
    by_cases hij : i = j
    · subst j
      simp [Basis.repr_self]
    · simp [Basis.repr_self, hij]
  have hdet : T.det = 1 := by
    rw [← LinearMap.det_toMatrix (B), hm, Matrix.det_diagonal, hprod, hsum]
    simp
  have hχ := centralNativeDetInverse_mul_det p
  change p ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ _) * T.det = 1 at hχ
  rw [hdet, mul_one] at hχ
  constructor
  · change |(∑ i ∈ Q.1.val, d i) + ∑ i ∈ Q.2.val, d i| ≤ 2
    rw [hsum, hsum, abs_le]
    split_ifs <;> omega
  · rw [pairCoordinate_corestrict_atPoint (φ)]
    rw [exteriorTensorDetInverse_atPoint_basis_smul (B) p (fun i ↦ (2 : ℂ) ^ d i) hT Q,
      hχ, one_mul, hprod, hprod, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]

private local instance exteriorTensorAddCommGroup (a b : ℕ) :
    AddCommGroup ((⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ))) :=
  TensorProduct.addCommGroup

/-- A compact map from the determinant-twisted exterior tensor to the
prescribed discrete-plane and line tensor is determined by the positive
extremal coefficient. -/
theorem centralOrdinaryExteriorInducing_zero_of_positiveCoordinate_zero
    {a b : ℕ} {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (F : ((⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ))) →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (φ).toCoalgHom
      (centralNativeExteriorTensorDetInverse n a b)).coact = Z.coact ∘ₗ F)
    (hzero : (R.basis.coord (fun _ ↦ (true, 0))).comp F = 0) :
    F = 0 := by
  let C := corestrictRationalComodule (φ).toCoalgHom (centralNativeExteriorTensorDetInverse n a b)
  apply centralOrdinaryInducing_zero_of_positiveCoordinate_zero hs C
    (((B).exteriorPower a).tensorProduct ((B).exteriorPower b)) S R _ F hF hzero
  intro k x hx hℓ Q
  exact ⟨_, centralOrdinaryExteriorTensor_singlePlaneDegree hs k x hx hℓ Q⟩

end ClassicalFPP.SectionFour
