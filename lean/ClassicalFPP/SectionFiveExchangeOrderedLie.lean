import ClassicalFPP.SectionFiveExchangeCasimir
import ClassicalFPP.SectionFiveMinusculeQuotient
import ClassicalFPP.SectionFiveMinusculeCoroots
import ClassicalFPP.SectionFiveHighestSubmodule
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The explicit interchange of the two symplectic planes in exchange order. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "Mat" => Matrix ExchangeIndex ExchangeIndex ℂ

/-- Interchange the two symplectic planes while retaining each plane's signs. -/
def exchangePlaneSwap : ExchangeIndex ≃ ExchangeIndex :=
  Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)

/-- The existing matrix algebra equivalence for this prescribed interchange. -/
def exchangePlaneSwapMatrixEquiv : Mat ≃ₐ[ℂ] Mat :=
  Matrix.reindexAlgEquiv ℂ ℂ exchangePlaneSwap

theorem exchangePlaneSwapMatrixEquiv_transpose (X : Mat) :
    (exchangePlaneSwapMatrixEquiv X).transpose = exchangePlaneSwapMatrixEquiv X.transpose := by
  ext i j
  rfl

theorem exchangePlaneSwapMatrixEquiv_J :
    exchangePlaneSwapMatrixEquiv (Matrix.J (Fin 2) ℂ) = Matrix.J (Fin 2) ℂ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [exchangePlaneSwapMatrixEquiv, exchangePlaneSwap, Matrix.reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

/-- The symplectic Lie equivalence is the existing transpose-compatible
skew-adjoint restriction; no new Lie algebra structure is introduced. -/
def exchangePlaneSwapLieEquiv : exchangeLie ≃ₗ⁅ℂ⁆ exchangeLie :=
  (skewAdjointMatricesLieSubalgebraEquivTranspose (Matrix.J (Fin 2) ℂ)
    exchangePlaneSwapMatrixEquiv exchangePlaneSwapMatrixEquiv_transpose).trans
      (LieEquiv.ofEq _ _ (by rw [exchangePlaneSwapMatrixEquiv_J]; rfl))

@[simp] theorem exchangePlaneSwapLieEquiv_val (X : exchangeLie) :
    (exchangePlaneSwapLieEquiv X).val = exchangePlaneSwapMatrixEquiv X.val := rfl

/-- Standard Cartan coordinate zero becomes the first exchange coordinate,
which belongs to the second prescribed symplectic plane. -/
theorem exchangePlaneSwapLieEquiv_diagonal (a : Fin 2 → ℂ) :
    exchangePlaneSwapLieEquiv (minusculeDiagonal a).val = exchangeH (a 0) (a 1) := by
  apply Subtype.ext
  rw [exchangePlaneSwapLieEquiv_val]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [exchangePlaneSwapMatrixEquiv, exchangePlaneSwap, minusculeDiagonal,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, exchangeH, exchangeCartan,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal, Matrix.fromBlocks, Sum.inl_ne_inr, Sum.inr_ne_inl]

/-- The two standard positive simple roots become the first two prescribed
exchange positive roots, with their original coefficients. -/
theorem exchangePlaneSwapLieEquiv_simple (i : Fin 1 ⊕ Unit) :
    exchangePlaneSwapLieEquiv (minusculeSimpleSymplecticRoot 1 i) =
      Sum.elim (fun _ : Fin 1 ↦ exchangeE 0) (fun _ : Unit ↦ (2 : ℂ) • exchangeE 1) i := by
  rcases i with i | i
  · fin_cases i
    apply Subtype.ext
    rw [exchangePlaneSwapLieEquiv_val]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [minusculeSimpleSymplecticRoot, minusculeDifferenceRoot,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
        exchangePlaneSwapMatrixEquiv, exchangePlaneSwap, exchangeE, exchangePositiveRoot,
        Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks, Matrix.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]
  · cases i
    apply Subtype.ext
    rw [exchangePlaneSwapLieEquiv_val]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [minusculeSimpleSymplecticRoot, minusculeLongRoot, SectionFour.symplecticUpper,
        SectionFour.symmetricRoot, exchangePlaneSwapMatrixEquiv, exchangePlaneSwap,
        exchangeE, exchangePositiveRoot, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.single_apply, Fin.last,
        Sum.inl_ne_inr, Sum.inr_ne_inl]

section HighestTransport
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]

/-- The prescribed exchange Cartan and two simple-root equations give the
standard highest weight after the explicit plane interchange. -/
theorem exchangeHighest_isHighestWeightVector (A B : ℂ) (v : M) (hv : v ≠ 0)
    (hCartan : ∀ u w : ℂ, ⁅exchangeH u w, v⁆ = (A * u + B * w) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) :
    let f := (LieModule.toEnd ℂ exchangeLie M).comp exchangePlaneSwapLieEquiv.toLieHom
    letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M f
    letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M f
    IsHighestWeightVector (minusculeCartan (I := Fin 2)) (minusculePositiveAlgebra 1)
      (minusculeRowWeight ![A, B]) v := by
  let a := LieModule.toEnd ℂ exchangeLie M
  have hc (u w : ℂ) : a (exchangeH u w) v = (A * u + B * w) • v := hCartan u w
  have he₀ : a (exchangeE 0) v = 0 := hE₀
  have he₁ : a (exchangeE 1) v = 0 := hE₁
  let f := a.comp exchangePlaneSwapLieEquiv.toLieHom
  letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M f
  letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M f
  change IsHighestWeightVector (minusculeCartan (I := Fin 2)) (minusculePositiveAlgebra 1)
    (minusculeRowWeight ![A, B]) v
  refine ⟨hv, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro H
    have hd : H.val = (minusculeDiagonal
        (fun i ↦ H.val.val (.inl i) (.inl i))).val := minusculeCartan_eq_levi H
    have hdiag := (congrArg exchangePlaneSwapLieEquiv hd).trans
      (exchangePlaneSwapLieEquiv_diagonal (fun i ↦ H.val.val (.inl i) (.inl i)))
    change a (exchangePlaneSwapLieEquiv H.val) v = _
    rw [hdiag, hc]
    congr 1
    simp only [minusculeRowWeight, Fin.sum_univ_two, LinearMap.add_apply,
      LinearMap.smul_apply, minusculeCartanCoordinate_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
  · intro X hX
    induction hX using LieSubalgebra.lieSpan_induction with
    | mem X hX =>
      obtain ⟨i, rfl⟩ := hX
      change a (exchangePlaneSwapLieEquiv (minusculeSimpleSymplecticRoot 1 i)) v = 0
      rw [exchangePlaneSwapLieEquiv_simple]
      rcases i with i | i
      · exact he₀
      · change a ((2 : ℂ) • exchangeE 1) v = 0
        rw [map_smul, LinearMap.smul_apply, he₁, smul_zero]
    | zero => exact zero_lie _
    | add X Y _ _ hX hY => simp only [add_lie, hX, hY, add_zero]
    | smul c X _ hX => simp only [smul_lie, hX, smul_zero]
    | lie X Y _ _ hX hY =>
      simpa only [hX, hY, lie_zero, add_zero] using (leibniz_lie X Y v).symm

/-- The earlier finite symplectic highest-vector theorem applies directly
in the explicit exchange order. -/
theorem exchangeHighest_ordered_lieSpan_irreducible [Module.Finite ℂ M]
    (A B : ℂ) (v : M) (hv : v ≠ 0)
    (hCartan : ∀ u w : ℂ, ⁅exchangeH u w, v⁆ = (A * u + B * w) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) :
    let f := (LieModule.toEnd ℂ exchangeLie M).comp exchangePlaneSwapLieEquiv.toLieHom
    letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M f
    letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M f
    LieModule.IsIrreducible ℂ exchangeLie (LieSubmodule.lieSpan ℂ exchangeLie {v}) := by
  let f := (LieModule.toEnd ℂ exchangeLie M).comp exchangePlaneSwapLieEquiv.toLieHom
  have h := exchangeHighest_isHighestWeightVector A B v hv hCartan hE₀ hE₁
  letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M f
  letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M f
  exact isIrreducible_lieSpan_symplectic_highest (n := 1) (minusculeRowWeight ![A, B]) v h
end HighestTransport

end ClassicalFPP.SectionFive
