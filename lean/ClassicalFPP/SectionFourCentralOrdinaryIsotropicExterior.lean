import ClassicalFPP.SectionFourCentralOrdinaryIsotropicBasis
import ClassicalFPP.RationalExteriorCoefficientExpansion
import ClassicalFPP.SectionFourPlaneOrthogonalRelations
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompact
import ClassicalFPP.SectionFourSignExteriorTypes
import ClassicalFPP.CorestrictionTensor

/-! The exterior vectors with a common isotropic orientation on each paired plane. -/

noncomputable section

open Module Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "R" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "V" => Fin n → ℂ
local notation "d" => corestrictRationalComodule
  (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom (centralNativeCompactDefining n)
local notation "B" => centralOrdinaryIsotropicBasis s hs

/-- Enumeration of the paired split eigenspaces. -/
abbrev centralOrdinaryPairedAxis (i : Fin s) : Fin (n - s) :=
  ⟨i.val, by have := i.isLt; omega⟩

/-- The two defining isotropic vectors on a paired split eigenspace. -/
def centralOrdinaryIsotropicPlaneVector (i : Fin s) (t : Fin 2) : V :=
  (B) (centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs i) i.isLt t).val

/-- The matrix coefficients of the corresponding isotropic vectors. -/
def centralOrdinaryIsotropicPlaneCoefficient (i : Fin s) (t u : Fin 2) : R :=
  centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt
    (RealPlane.planeOrthogonalGenericMatrix t u)

/-- The vector on the unpaired split eigenspace with the specified index. -/
def centralOrdinaryExteriorLineVector (q : centralOrdinaryLineIndices (n := n) s) : V :=
  (B) (centralOrdinaryLineAxis s hs q).val

/-- In both wedges take the same isotropic vector on each plane. In the first
wedge append the specified ordered family of unpaired line vectors. -/
def centralOrdinaryIsotropicExteriorVector {k : ℕ}
    (L : Fin k → centralOrdinaryLineIndices (n := n) s) (u : Fin s → Fin 2) :
    (⋀[ℂ]^(s + k) V) ⊗[ℂ] (⋀[ℂ]^s V) :=
  let x := exteriorPower.ιMulti ℂ s (fun i ↦ centralOrdinaryIsotropicPlaneVector s hs i (u i))
  let y := exteriorPower.ιMulti ℂ k (fun i ↦ centralOrdinaryExteriorLineVector s hs (L i))
  wedgeProduct x y ⊗ₜ[ℂ] x

private theorem planeCoefficient_mul_eq_zero (i : Fin s) (t r u : Fin 2) (h : t ≠ r) :
    centralOrdinaryIsotropicPlaneCoefficient s hs i t u *
      centralOrdinaryIsotropicPlaneCoefficient s hs i r u = 0 := by
  let M := RealPlane.planeOrthogonalGenericMatrix
  have hz : M t u * M r u = 0 := by
    fin_cases t <;> fin_cases r
    · exact (h rfl).elim
    · exact RealPlane.planeOrthogonalGenericMatrix_column_product u
    · rw [mul_comm]
      exact RealPlane.planeOrthogonalGenericMatrix_column_product u
    · exact (h rfl).elim
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt
  change f (M t u) * f (M r u) = 0
  rw [← map_mul, hz, map_zero]

/-- The exterior tensor on the actual ordinary compact intersection has
the squared isotropic coefficients on each plane and the product of
the chosen line signs. -/
theorem centralOrdinaryIsotropicExteriorVector_coact {k : ℕ}
    (L : Fin k → centralOrdinaryLineIndices (n := n) s) (u : Fin s → Fin 2) :
    letI := exteriorPowerComodule (d) (s + k)
    letI := exteriorPowerComodule (d) s
    (tensor ℂ R (⋀[ℂ]^(s + k) V) (⋀[ℂ]^s V)).coact
      (centralOrdinaryIsotropicExteriorVector s hs L u) =
        ∑ t : Fin s → Fin 2, centralOrdinaryIsotropicExteriorVector s hs L t ⊗ₜ[ℂ]
          ((∏ i, (centralOrdinaryLineCharacter s hs (L i) : R)) *
            ∏ i, centralOrdinaryIsotropicPlaneCoefficient s hs i (t i) (u i) ^ 2) := by
  let y := exteriorPower.ιMulti ℂ k (fun i ↦ centralOrdinaryExteriorLineVector s hs (L i))
  have hy : (exteriorPowerComodule (d) k).coact y =
      y ⊗ₜ[ℂ] ∏ i, (centralOrdinaryLineCharacter s hs (L i) : R) := by
    have h := exteriorPowerComodule_ιMulti_of_coefficient_sum (I := fun _ ↦ Unit) (d)
      (fun i ↦ centralOrdinaryExteriorLineVector s hs (L i))
      (fun i _ ↦ centralOrdinaryExteriorLineVector s hs (L i))
      (fun i _ ↦ (centralOrdinaryLineCharacter s hs (L i) : R))
      (fun i ↦ by simpa [centralOrdinaryExteriorLineVector] using centralOrdinaryIsotropicBasis_line_coaction s hs (L i))
    simpa [y] using h
  exact exteriorTensor_diagonal_coaction (d) (centralOrdinaryIsotropicPlaneVector s hs)
    (fun i t ↦ centralOrdinaryIsotropicPlaneCoefficient s hs i t (u i)) u
    (fun i ↦ centralOrdinaryIsotropicBasis_plane_coaction s hs (centralOrdinaryPairedAxis s hs i) i.isLt (u i))
    (fun i t r h ↦ planeCoefficient_mul_eq_zero s hs i t r (u i) h) y _ hy

private def pairedAxisEquiv : Fin s ≃ {q : Fin (n - s) // q.val < s} where
  toFun i := ⟨centralOrdinaryPairedAxis s hs i, i.isLt⟩
  invFun q := ⟨q.val.val, q.prop⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "χ" => fun q : Line ↦ (centralOrdinaryLineCharacter s hs q : R)
local notation "g" => fun i : Fin s ↦
  centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt
local notation "M" => RealPlane.planeOrthogonalGenericMatrix
local notation "Δ" => (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
  (centralOriginalOrdinaryComplexRestriction s hs)).det

/-- After multiplication by the ordinary compact determinant, the line
character is the product of the signs on the complementary lines.
The plane factors acquire the determinant used in the oriented
extremal basis of the prescribed discrete-plane representation. -/
theorem centralOrdinaryIsotropicExterior_determinantCoefficient {k : ℕ} (S : Finset Line)
    (L : Fin k ≃ S) (t u : Fin s → Bool) :
    ((∏ j, (χ) (L j).val) * (∏ i, centralOrdinaryIsotropicPlaneCoefficient s hs i
        (if t i then 0 else 1) (if u i then 0 else 1) ^ 2)) * Δ =
      (∏ q ∈ Sᶜ, (χ) q) *
        ∏ i, (g) i ((M).det * RealPlane.planeOrthogonalPowerCoefficient 2 (t i) (u i)) := by
  have hΔ : Δ = (∏ i, (g) i (M).det) * ∏ q, (χ) q := by
    rw [centralOrdinaryUniversal_native_det_planes_lines]
    congr 1
    exact (pairedAxisEquiv s hs).prod_comp
      (fun q ↦ centralOrdinaryPlaneIsotropicCoordinate s hs q.val q.prop (M).det) |>.symm
  have hL : (∏ j, (χ) (L j).val) = ∏ q ∈ S, (χ) q :=
    (L.prod_comp (fun q : S ↦ (χ) q.val)).trans (Finset.prod_coe_sort S (χ))
  have hχ : (∏ q ∈ S, (χ) q) * (∏ q, (χ) q) = ∏ q ∈ Sᶜ, (χ) q := by
    rw [← Finset.prod_compl_mul_prod S (χ)]
    calc
      _ = ((∏ q ∈ S, (χ) q) * (∏ q ∈ S, (χ) q)) * (∏ q ∈ Sᶜ, (χ) q) := by ac_rfl
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        have hsquare : (∏ q ∈ S, (χ) q * (χ) q) = 1 := by
          calc
            _ = ∏ _q ∈ S, (1 : R) := Finset.prod_congr rfl fun q _ ↦
              (pow_two ((χ) q)).symm.trans (centralOrdinaryLineCharacter_square s hs q)
            _ = 1 := Finset.prod_const_one
        rw [hsquare, one_mul]
  rw [hΔ, hL]
  calc
    _ = ((∏ q ∈ S, (χ) q) * (∏ q, (χ) q)) *
        ((∏ i, (g) i (M).det) * (∏ i, centralOrdinaryIsotropicPlaneCoefficient s hs i
          (if t i then 0 else 1) (if u i then 0 else 1) ^ 2)) := by ac_rfl
    _ = _ := by
      rw [hχ, ← Finset.prod_mul_distrib]
      apply congrArg ((· * ·) (∏ q ∈ Sᶜ, (χ) q))
      apply Finset.prod_congr rfl
      intro i _
      rw [map_mul, RealPlane.planeOrthogonalPowerCoefficient, map_pow]
      rfl

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs

private theorem restrictedDeterminant : (φ) (centralNativeDeterminant n : A) = Δ := by
  let _ := centralNativeCompactDefining n
  let b := Pi.basisFun ℂ (Fin n)
  let F := (compactUniversalCayleyMatrix n).toBlocks₂₂
  have hF : coefficientMatrix (C := A) b = F := by
    ext i j
    rw [coefficientMatrix_apply, matrixCoefficient_def, centralNativeCompactDefining_coact_basis,
      map_sum, map_sum]
    have hb (l : Fin n) : b.coord i ((Pi.basisFun ℂ (Fin n)) l) =
        if l = i then 1 else 0 := by
      change b.coord i (b l) = _
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, hb]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, one_smul]
    · intro l _ hl
      rw [if_neg hl, zero_smul]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  change (φ) (coefficientMatrix (C := A) b).det = (F.map (φ)).det
  rw [hF]
  exact (φ).toAlgHom.map_det F

private theorem restrictedInverseDeterminant :
    (φ) (((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) : A) = Δ := by
  let z := (φ) (((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) : A)
  have hz : z * Δ = 1 := by
    rw [← restrictedDeterminant s hs]
    change (φ) (((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) : A) *
      (φ) (centralNativeDeterminant n : A) = 1
    rw [← map_mul, GroupLike.val_inv, (centralNativeDeterminant n).2.antipode_mul_cancel, map_one]
  have hΔ : Δ * Δ = 1 := by
    rw [centralOrdinaryUniversal_native_det, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ _q : Fin (n - s), (1 : R) := by
        apply Finset.prod_congr rfl
        intro q _
        simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
          congrArg Matrix.det (centralOrdinaryComplexFiberCoefficient_orthogonal s hs q)
      _ = 1 := Finset.prod_const_one
  calc
    z = z * (Δ * Δ) := by rw [hΔ, mul_one]
    _ = Δ := by rw [← mul_assoc, hz, one_mul]

private def orientationEquiv : Bool ≃ Fin 2 where
  toFun t := if t then 0 else 1
  invFun i := decide (i = 0)
  left_inv t := by cases t <;> decide
  right_inv i := by fin_cases i <;> decide

/-- The coaction on the determinant-twisted exterior vectors on the ordinary
compact intersection, in the same orientation convention as the inducing
discrete-plane tensor. -/
theorem centralOrdinaryIsotropicExteriorVector_detInverse_coact {k : ℕ} (S : Finset Line)
    (L : Fin k ≃ S) (u : Fin s → Bool) :
    let C := corestrictRationalComodule (φ).toCoalgHom (centralNativeExteriorTensorDetInverse n (s + k) s)
    let z (t : Fin s → Bool) :=
      centralOrdinaryIsotropicExteriorVector s hs (fun j ↦ (L j).val) (orientationEquiv ∘ t)
    C.coact (z u) = ∑ t, z t ⊗ₜ[ℂ] ((∏ q ∈ Sᶜ, (χ) q) *
      ∏ i, (g) i ((M).det * RealPlane.planeOrthogonalPowerCoefficient 2 (t i) (u i))) := by
  intro C z
  let U := (⋀[ℂ]^(s + k) V) ⊗[ℂ] (⋀[ℂ]^s V)
  let h := (φ).toCoalgHom.toLinearMap
  let η : A := (((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) : A)
  let T : TauCeti.Comodule ℂ A U := centralNativeExteriorTensor n (s + k) s
  have hshift (x : U ⊗[ℂ] A) :
      TensorProduct.map LinearMap.id h (shift U η x) =
        shift U Δ (TensorProduct.map LinearMap.id h x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      change (v ⊗ₜ[ℂ] (φ) (b * η)) = v ⊗ₜ[ℂ] ((φ) b * Δ)
      rw [map_mul, restrictedInverseDeterminant s hs]
  let tensorD (c₁ : TauCeti.Comodule ℂ R (⋀[ℂ]^(s + k) V))
      (c₂ : TauCeti.Comodule ℂ R (⋀[ℂ]^s V)) : TauCeti.Comodule ℂ R U :=
    letI := c₁
    letI := c₂
    tensor ℂ R (⋀[ℂ]^(s + k) V) (⋀[ℂ]^s V)
  let T₁ := exteriorPowerComodule (centralNativeCompactDefining n) (s + k)
  let T₂ := exteriorPowerComodule (centralNativeCompactDefining n) s
  let D₁ := exteriorPowerComodule (d) (s + k)
  let D₂ := exteriorPowerComodule (d) s
  have he₁ : corestrictRationalComodule (φ).toCoalgHom T₁ = D₁ :=
    corestrict_exteriorPower_eq (φ) (centralNativeCompactDefining n) (s + k)
  have he₂ : corestrictRationalComodule (φ).toCoalgHom T₂ = D₂ :=
    corestrict_exteriorPower_eq (φ) (centralNativeCompactDefining n) s
  have htensor := (corestrict_tensor_eq (φ) T₁ T₂).trans (congrArg₂ tensorD he₁ he₂)
  have hT : TensorProduct.map LinearMap.id h (T.coact (z u)) = (tensorD D₁ D₂).coact (z u) :=
    congrArg (fun c : TauCeti.Comodule ℂ R U ↦ c.coact (z u)) htensor
  change TensorProduct.map LinearMap.id h (shift U η (T.coact (z u))) = _
  rw [hshift, hT]
  have hx := centralOrdinaryIsotropicExteriorVector_coact s hs (fun j ↦ (L j).val) (orientationEquiv ∘ u)
  change (tensorD D₁ D₂).coact (z u) = _ at hx
  rw [hx, map_sum]
  simp only [LinearMap.lTensor_tmul]
  apply Fintype.sum_equiv ((Equiv.arrowCongr (Equiv.refl (Fin s)) orientationEquiv).symm)
  intro t
  let b := ((Equiv.arrowCongr (Equiv.refl (Fin s)) orientationEquiv).symm t)
  have hb : orientationEquiv ∘ b = t := by
    funext i
    exact orientationEquiv.apply_symm_apply (t i)
  have hc := centralOrdinaryIsotropicExterior_determinantCoefficient s hs S L b u
  change ((∏ j, (χ) (L j).val) * (∏ i, centralOrdinaryIsotropicPlaneCoefficient s hs i
    ((orientationEquiv ∘ b) i) ((orientationEquiv ∘ u) i) ^ 2)) * Δ = _ at hc
  rw [hb] at hc
  change _ ⊗ₜ[ℂ] _ = z b ⊗ₜ[ℂ] _
  change _ ⊗ₜ[ℂ] _ = centralOrdinaryIsotropicExteriorVector s hs (fun j ↦ (L j).val)
    (orientationEquiv ∘ b) ⊗ₜ[ℂ] _
  rw [hb]
  exact congrArg (fun c : R ↦ centralOrdinaryIsotropicExteriorVector s hs (fun j ↦ (L j).val) t ⊗ₜ[ℂ] c) hc

end ClassicalFPP.SectionFour
