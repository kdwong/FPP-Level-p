import ClassicalFPP.SectionFourMatrixHighestModule
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourCompactPointSeparation

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

variable {m : ℕ} {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "n" => m + 1
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] A
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "L" => AlgebraicGroupLieAlgebra ℂ B

private theorem exists_rationalEquiv_of_matrixTangentHighest
    {C : Type*} [CommRing C] [HopfAlgebra ℂ C]
    (q : M ≃ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ C)
    (hC : AlgebraicPointsSeparate C) (hconn : ∀ e : C, e * e = e → e = 0 ∨ e = 1)
    (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)
    (hc : Nontrivial V ∧ letI := c; ∀ S : TauCeti.Subcomodule ℂ C V, S = ⊥ ∨ S = ⊤)
    (hd : Nontrivial W ∧ letI := d; ∀ S : TauCeti.Subcomodule ℂ C W, S = ⊥ ∨ S = ⊤)
    (μ : Fin n → ℂ) (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hcD : letI := c; ∀ H : matrixDiagonalLie n,
      lieAction V (q H.val) v = matrixRowWeight n μ H • v)
    (hdD : letI := d; ∀ H : matrixDiagonalLie n,
      lieAction W (q H.val) w = matrixRowWeight n μ H • w)
    (hcE : letI := c; ∀ i j : Fin n, i < j → lieAction V (q (Matrix.single i j 1)) v = 0)
    (hdE : letI := d; ∀ i j : Fin n, i < j → lieAction W (q (Matrix.single i j 1)) w = 0) :
    ∃ e : (pointRepresentation c).Equiv (pointRepresentation d), e v = w := by
  let _ := c
  let _ := d
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C) :=
    Module.Finite.of_injective q.symm.toLinearMap q.symm.injective
  let ρV := (lieAction V).comp q.toLieHom
  let ρW := (lieAction W).comp q.toLieHom
  let _ : LieRingModule M V := LieRingModule.compLieHom V ρV
  let _ : LieModule ℂ M V := LieModule.compLieHom V ρV
  let _ : LieRingModule M W := LieRingModule.compLieHom W ρW
  let _ : LieModule ℂ M W := LieModule.compLieHom W ρW
  let N := (matrixLowerStrictLie n).comap q.symm.toLieHom
  let P := (matrixUpperLie n).comap q.symm.toLieHom
  let h : matrixDiagonalLie n := matrixDiagonalParameter n (fun i ↦ -(i.val : ℂ))
  let H := q h.val
  let α (p : MatrixLowerIndex n) := -matrixLowerWeight n p h
  have hh (i : Fin n) : (h.val i i).re = -(i.val : ℝ) := by
    simp [h, matrixDiagonalParameter]
  have hα (p : MatrixLowerIndex n) : 0 < (α p).re := by
    change 0 < (-(h.val p.val.1 p.val.1 - h.val p.val.2 p.val.2)).re
    rw [Complex.neg_re, Complex.sub_re, hh, hh]
    have hp : (p.val.2.val : ℝ) < p.val.1.val := by exact_mod_cast p.property
    linarith
  have hspan : N.toSubmodule ⊔ P.toSubmodule = ⊤ := by
    apply top_unique
    intro X _
    have hx : q.symm X ∈ (matrixLowerStrictLie n).toSubmodule ⊔ (matrixUpperLie n).toSubmodule := by
      rw [(matrix_triangular_isCompl n).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr ⟨q a, ?_, q b, ?_, ?_⟩
    · change q.symm (q a) ∈ (matrixLowerStrictLie n).toSubmodule
      rwa [q.symm_apply_apply]
    · change q.symm (q b) ∈ (matrixUpperLie n).toSubmodule
      rwa [q.symm_apply_apply]
    · rw [← map_add, hab, q.apply_symm_apply]
  have hN : N.toSubmodule ≤ ⨆ p, (LieAlgebra.ad ℂ (AlgebraicGroupLieAlgebra ℂ C) H).eigenspace (-α p) := by
    intro X hX
    let x : matrixLowerStrictLie n := ⟨q.symm X, hX⟩
    let j := q.toLinearMap.comp (matrixLowerStrictLie n).incl.toLinearMap
    have hx : (∑ p, (matrixLowerBasis n).repr x p • j (matrixLowerBasis n p)) = X := calc
      _ = j (∑ p, (matrixLowerBasis n).repr x p • matrixLowerBasis n p) := by
        simp only [map_sum, map_smul]
      _ = j x := congrArg j ((matrixLowerBasis n).sum_repr x)
      _ = X := q.apply_symm_apply X
    rw [← hx]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem p
    apply Module.End.mem_eigenspace_iff.mpr
    apply q.symm.injective
    change q.symm ⁅H, j (matrixLowerBasis n p)⁆ = q.symm ((-α p) • j (matrixLowerBasis n p))
    have hj : q.symm (j (matrixLowerBasis n p)) = (matrixLowerBasis n p).val :=
      q.symm_apply_apply _
    rw [LieEquiv.map_lie, map_smul, show q.symm H = h.val from q.symm_apply_apply _, hj]
    simpa only [α, neg_neg] using matrixLowerBasis_weight n p h
  have hb (X : AlgebraicGroupLieAlgebra ℂ C) (hX : X ∈ P) : ∃ z : ℂ,
      lieAction V X v = z • v ∧ lieAction W X w = z • w := by
    let X₁ : matrixUpperLie n := ⟨q.symm X, hX⟩
    refine ⟨matrixUpperWeight n μ X₁, ?_, ?_⟩
    · have hX₁ := matrix_upper_eigen_of_highest μ v hcD (matrix_positive_annihilates_of_units v hcE) X₁
      change lieAction V (q (q.symm X)) v = _ at hX₁
      rwa [q.apply_symm_apply] at hX₁
    · have hX₁ := matrix_upper_eigen_of_highest μ w hdD (matrix_positive_annihilates_of_units w hdE) X₁
      change lieAction W (q (q.symm X)) w = _ at hX₁
      rwa [q.apply_symm_apply] at hX₁
  obtain ⟨F, hF, hcol⟩ := exists_rationalEquiv_of_same_highestWeight hC hconn
    hc hd N P hspan H α hα hN (matrixRowWeight n μ h) v w hv hw (hcD h) (hdD h) hb
  exact ⟨Representation.Equiv.mk F (fun p ↦ LinearMap.ext fun z ↦
    (atPoint_natural p.ofConv F.toLinearMap hcol z).symm), hF⟩

/-- The original compact complexification has the usual highest weight
uniqueness in native general linear coordinates. -/
theorem exists_nativeCompactEquiv_of_matrixHighest
    (c : RationalRepresentation A V) (d : RationalRepresentation A W)
    (hc : Nontrivial V ∧
      letI := c; ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (hd : Nontrivial W ∧
      letI := d; ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤)
    (μ : Fin n → ℂ) (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hcD : ∀ H : matrixDiagonalLie n,
      originalCompactMatrixAction n c H.val v = matrixRowWeight n μ H • v)
    (hdD : ∀ H : matrixDiagonalLie n,
      originalCompactMatrixAction n d H.val w = matrixRowWeight n μ H • w)
    (hcE : ∀ i j : Fin n, i < j → originalCompactMatrixAction n c (Matrix.single i j 1) v = 0)
    (hdE : ∀ i j : Fin n, i < j → originalCompactMatrixAction n d (Matrix.single i j 1) w = 0) :
    ∃ e : (pointRepresentation c).Equiv (pointRepresentation d), e v = w := by
  let q := (originalNativeCompactLieEquiv n).symm.trans (originalCompactTangentEquiv n)
  exact exists_rationalEquiv_of_matrixTangentHighest (m := m) (C := B) q
    (compactCoordinateAlgebraicPointsSeparate n) (compactOriginalCoordinate_connected n)
    c d hc hd μ v w hv hw hcD hdD hcE hdE

end ClassicalFPP.SectionFour
