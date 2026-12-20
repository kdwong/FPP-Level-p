import ClassicalFPP.SectionFiveQuaternionicUniversalProductInverse
import ClassicalFPP.SectionFiveQuaternionicContentStabilizerIdeal

/-! Universal matrix coefficients of the original quaternionic compact adjoint action. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "K" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] K
local notation "I" => Fin p ⊕ Fin q
local notation "Idx" => I ⊕ I
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "e" => quaternionicSymplecticComplexification ε hε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Group Points := AlgHom.convGroup (R := ℂ) (A := B) (C := ℂ)

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ G := isKilling_complexification

/-- An entry of the complexified defining Lie representation. -/
def quaternionicLieMatrixEntry (i j : Idx) : G →ₗ[ℂ] ℂ :=
  (LinearMap.proj j).comp ((LinearMap.proj i).comp
    ((LieAlgebra.Symplectic.sp I ℂ).incl.toLinearMap.comp (e).toLinearEquiv.toLinearMap))

theorem quaternionicLieMatrixEntry_apply (i j : Idx) (X : G) :
    quaternionicLieMatrixEntry i j X = ((e) X).val i j := rfl

theorem quaternionicLieMatrixEntry_tensor_ext {S : Type*}
    [AddCommGroup S] [Module ℂ S] {x y : G ⊗[ℂ] S}
    (h : ∀ i j, originalLeftComponent (quaternionicLieMatrixEntry i j) x =
      originalLeftComponent (quaternionicLieMatrixEntry i j) y) : x = y := by
  apply ClassicalFPP.CompactHecke.tensor_eq_of_components
  intro f
  apply (e).injective
  apply Subtype.ext
  ext i j
  exact (originalLeftComponent_contraction (quaternionicLieMatrixEntry i j) f x).symm.trans
    ((congrArg f (h i j)).trans
      (originalLeftComponent_contraction (quaternionicLieMatrixEntry i j) f y))

/-- Universal coefficients of the original compact adjoint coaction. -/
theorem originalQuaternionicAdjoint_coefficient (X : G) (i j : Idx) :
    originalLeftComponent (quaternionicLieMatrixEntry i j)
        ((P).adjoint.coact X) =
      ((quaternionicCompactProductUniversal p q).val *
        ((e) X).val.map (algebraMap ℂ B) *
          ((quaternionicCompactProductUniversal p q)⁻¹).val) i j := by
  apply quaternionicCompactProductAlgebraicPointsSeparate p q
  intro f
  have hl := originalLeftComponent_contraction (quaternionicLieMatrixEntry i j)
    f.toLinearMap ((P).adjoint.coact X)
  refine hl.trans ?_
  change ((e) (atPoint f (quaternionicCompactOriginalAdjoint p q) X)).val i j = _
  rw [← WithConv.ofConv_toConv f,
    quaternionicCompactOriginalAdjoint_atPoint p q (toConv f)]
  have hX : (((e) X).val.map (algebraMap ℂ B)).map f.toRingHom = ((e) X).val := by
    ext k l
    exact f.commutes _
  change ((quaternionicCompactProductPoints p q (toConv f)).val *
      ((e) X).val *
        (quaternionicCompactProductPoints p q (toConv f)⁻¹).val) i j =
      (((quaternionicCompactProductUniversal p q).val *
        ((e) X).val.map (algebraMap ℂ B) *
          ((quaternionicCompactProductUniversal p q)⁻¹).val).map f.toRingHom) i j
  rw [Matrix.map_mul (f := f.toRingHom), Matrix.map_mul (f := f.toRingHom),
    quaternionicCompactProductUniversal_map_point,
    quaternionicCompactProductUniversal_inv_map_point, hX]

theorem originalQuaternionicAdjoint_specialize_coefficient
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (r : B →ₐ[ℂ] S) (X : G) (i j : Idx) :
    originalLeftComponent (quaternionicLieMatrixEntry i j)
      (TensorProduct.map LinearMap.id r.toLinearMap ((P).adjoint.coact X)) =
    (((quaternionicCompactProductUniversal p q).val.map r.toRingHom) *
      ((e) X).val.map (algebraMap ℂ S) *
        (((quaternionicCompactProductUniversal p q)⁻¹).val.map r.toRingHom)) i j := by
  rw [originalLeftComponent_map, originalQuaternionicAdjoint_coefficient]
  have hX : (((e) X).val.map (algebraMap ℂ B)).map r.toRingHom =
      ((e) X).val.map (algebraMap ℂ S) := by
    ext k l
    exact r.commutes _
  change (((quaternionicCompactProductUniversal p q).val *
      ((e) X).val.map (algebraMap ℂ B) *
        ((quaternionicCompactProductUniversal p q)⁻¹).val).map r.toRingHom) i j = _
  rw [Matrix.map_mul (f := r.toRingHom), Matrix.map_mul (f := r.toRingHom), hX]

private theorem matrix_conjugation_eq_iff_commute
    {S : Type*} [CommRing S] [Fintype Idx] [DecidableEq Idx]
    (M N H : Matrix Idx Idx S) (hMN : M * N = 1) (hNM : N * M = 1) :
    M * H * N = H ↔ Commute M H := by
  constructor
  · intro h
    apply (commute_iff_eq M H).mpr
    calc
      M * H = (M * H * N) * M := by rw [Matrix.mul_assoc, hNM, Matrix.mul_one]
      _ = H * M := by rw [h]
  · intro h
    calc
      M * H * N = H * (M * N) := by rw [h.eq, Matrix.mul_assoc]
      _ = H := by rw [hMN, Matrix.mul_one]

/-- Over every complex coefficient algebra, the original adjoint fixes an
element precisely when the defining matrix commutes with its Lie matrix. -/
theorem originalQuaternionicAdjoint_specialize_fixed_iff
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (r : B →ₐ[ℂ] S) (X : G) :
    TensorProduct.map LinearMap.id r.toLinearMap ((P).adjoint.coact X) =
        X ⊗ₜ[ℂ] (1 : S) ↔
      Commute ((quaternionicCompactProductUniversal p q).val.map r.toRingHom)
        (((e) X).val.map (algebraMap ℂ S)) := by
  let U := quaternionicCompactProductUniversal p q
  let M := U.val.map r.toRingHom
  let N := (U⁻¹).val.map r.toRingHom
  let H := ((e) X).val.map (algebraMap ℂ S)
  have hMN : M * N = 1 := by
    have hu : U.val * (U⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel U)
    have hf := congrArg (fun T : Matrix Idx Idx B ↦ T.map r.toRingHom) hu
    simpa only [Matrix.map_mul (f := r.toRingHom),
      Matrix.map_one _ (map_zero r.toRingHom) (map_one r.toRingHom), M, N] using hf
  have hNM : N * M = 1 := by
    have hu : (U⁻¹).val * U.val = 1 := congrArg Subtype.val (inv_mul_cancel U)
    have hf := congrArg (fun T : Matrix Idx Idx B ↦ T.map r.toRingHom) hu
    simpa only [Matrix.map_mul (f := r.toRingHom),
      Matrix.map_one _ (map_zero r.toRingHom) (map_one r.toRingHom), M, N] using hf
  change _ ↔ Commute M H
  rw [← matrix_conjugation_eq_iff_commute M N H hMN hNM]
  constructor
  · intro h
    ext i j
    have he := congrArg (originalLeftComponent (quaternionicLieMatrixEntry i j)) h
    rw [originalQuaternionicAdjoint_specialize_coefficient,
      originalLeftComponent_tmul] at he
    simpa only [M, N, H, quaternionicLieMatrixEntry_apply,
      Algebra.smul_def, mul_one, Matrix.map_apply] using he
  · intro h
    apply quaternionicLieMatrixEntry_tensor_ext
    intro i j
    rw [originalQuaternionicAdjoint_specialize_coefficient,
      originalLeftComponent_tmul]
    have he := congrArg (fun T : Matrix Idx Idx S ↦ T i j) h
    simpa only [M, N, H, quaternionicLieMatrixEntry_apply,
      Algebra.smul_def, mul_one, Matrix.map_apply] using he

end ClassicalFPP.SectionFive
