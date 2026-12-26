import ClassicalFPP.SectionFiveQuaternionicBlockProductPoint
import ClassicalFPP.SectionFiveQuaternionicNoncompactTensorEquiv
import ClassicalFPP.SectionFiveQuaternionicProductPointBlocks
import ClassicalFPP.CartanNoncompactCoaction

/-! Rational equivalence between the defining tensor product and the
original noncompact Cartan summand. -/

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open LieAlgebra Langlands.RealCoveringGroups Matrix
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive
variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The linear tensor equivalence agrees with the symplectic matrix
identification of the original noncompact space. -/
theorem originalQuaternionicNoncompactTensorEquiv_matrix
    (t : (Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ)) :
    ((quaternionicSymplecticComplexification ε hε)
      ((originalQuaternionicNoncompactTensorEquiv p q t).val)).val =
      (quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q) t).val := by
  change ((quaternionicSymplecticComplexification ε hε)
    ((quaternionicSymplecticComplexification ε hε).symm
      (quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q) t).val)).val = _
  rw [LieEquiv.apply_symm_apply]

/-- The original compact product acts equivariantly through the tensor
product of its two defining rational representations. -/
theorem originalQuaternionicNoncompactTensorEquiv_atPoint
    (k : WithConv ((ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] ℂ))
    (t : (Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ)) :
    let P := originalQuaternionicSymplecticCartanPair p q
    let hC := quaternionicCompactProductAlgebraicPointsSeparate p q
    let c := productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
    let d := P.noncompactAdjointComodule hC
    let F := originalQuaternionicNoncompactTensorEquiv p q
    F (atPoint k.ofConv c t) = atPoint k.ofConv d (F t) := by
  intro P hC c d F
  let e := quaternionicSymplecticComplexification ε hε
  let T := quaternionicNoncompactTensorEquiv (I := Fin p) (J := Fin q)
  let E := quaternionicCompactBlockCoordinates (Fin p) (Fin q)
  let kp := quaternionicCompactProductPoints p q k
  let f₁ := k.ofConv.comp (productCoordinateInl
    (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).toAlgHom
  let f₂ := k.ofConv.comp (productCoordinateInr
    (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).toAlgHom
  have hA : toSymplecticBlocks p ℂ ((quaternionicCompactUniversal p).val.map f₁) ∈
      Matrix.symplecticGroup (Fin p) ℂ := by
    have hh := SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic p) f₁
    rwa [toSymplecticBlocks_map] at hh
  have hB : toSymplecticBlocks q ℂ ((quaternionicCompactUniversal q).val.map f₂) ∈
      Matrix.symplecticGroup (Fin q) ℂ := by
    have hh := SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic q) f₂
    rwa [toSymplecticBlocks_map] at hh
  let A : Matrix.symplecticGroup (Fin p) ℂ :=
    ⟨toSymplecticBlocks p ℂ ((quaternionicCompactUniversal p).val.map f₁), hA⟩
  let B : Matrix.symplecticGroup (Fin q) ℂ :=
    ⟨toSymplecticBlocks q ℂ ((quaternionicCompactUniversal q).val.map f₂), hB⟩
  have hblock : E kp.val = Matrix.fromBlocks A.val 0 0 B.val := by
    simpa only [E, kp, A, B, f₁, f₂] using quaternionicCompactProductPoints_blocks p q k
  have hblockInv : E (kp⁻¹).val =
      Matrix.fromBlocks (A⁻¹).val 0 0 (B⁻¹).val :=
    quaternionicCompactBlock_inverse kp A B hblock
  have hprod : atPoint k.ofConv c t =
      TensorProduct.map A.val.mulVecLin B.val.mulVecLin t := by
    simpa only [c, A, B, f₁, f₂] using quaternionicBlockProduct_atPoint p q k.ofConv t
  letI := P.adjoint
  letI := d
  letI := c
  have hn := atPoint_natural k.ofConv P.p.subtype
    (P.noncompactAdjointComodule_inclusion hC) (F t)
  apply Subtype.ext
  apply e.injective
  apply Subtype.ext
  rw [hprod]
  change (e (F (TensorProduct.map A.val.mulVecLin B.val.mulVecLin t)).val).val =
    (e (atPoint k.ofConv d (F t)).val).val
  have hPk : kp.val = E.symm (Matrix.fromBlocks A.val 0 0 B.val) := by
    calc
      _ = E.symm (E kp.val) := (E.symm_apply_apply _).symm
      _ = _ := congrArg E.symm hblock
  have hPkInv : (kp⁻¹).val =
      E.symm (Matrix.fromBlocks (A⁻¹).val 0 0 (B⁻¹).val) := by
    calc
      _ = E.symm (E (kp⁻¹).val) := (E.symm_apply_apply _).symm
      _ = _ := congrArg E.symm hblockInv
  have hconj : kp.val * (T t).val * (kp⁻¹).val =
      (T (TensorProduct.map A.val.mulVecLin B.val.mulVecLin t)).val := by
    rw [hPk, hPkInv]
    exact quaternionicNoncompactTensor_conjugation A B t
  have hr : (e (atPoint k.ofConv d (F t)).val).val =
      kp.val * (T t).val * (kp⁻¹).val := by
    have hh := quaternionicCompactOriginalAdjoint_atPoint p q k (F t).val
    change (e (atPoint k.ofConv P.adjoint (P.p.subtype (F t)))).val = _ at hh
    rw [hn] at hh
    rw [map_inv (quaternionicCompactProductPoints p q) k] at hh
    change (e (atPoint k.ofConv d (F t)).val).val =
      kp.val * (e (F t).val).val * (kp⁻¹).val at hh
    rw [originalQuaternionicNoncompactTensorEquiv_matrix p q t] at hh
    exact hh
  rw [originalQuaternionicNoncompactTensorEquiv_matrix p q, hr]
  exact hconj.symm

end ClassicalFPP.SectionFive
