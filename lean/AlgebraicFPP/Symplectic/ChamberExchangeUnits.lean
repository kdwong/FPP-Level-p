import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction
import ClassicalFPP.SectionFiveExchangeCasimir
import ClassicalFPP.SectionFiveMinusculePositive
import ClassicalFPP.SectionFiveMinusculeWeights

/-! Matrix units in a pair of exchanging quaternionic planes. -/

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

variable {s m : ℕ}

abbrev exchangeCoordinateExtension {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (e : I ⊕ J ≃ K) : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₗ[ℂ] Matrix (K ⊕ K) (K ⊕ K) ℂ :=
  let B : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₗ[ℂ] Matrix ((I ⊕ I) ⊕ (J ⊕ J))
      ((I ⊕ I) ⊕ (J ⊕ J)) ℂ :=
    { toFun := fun M ↦ Matrix.fromBlocks M 0 0 0
      map_add' := by intro M N; ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
      map_smul' := by intro c M; ext (i | i) (j | j) <;> simp [Matrix.fromBlocks] }
  (symplecticCoordinateReindex (S := ℂ) e).toLinearMap.comp
    ((quaternionicCompactBlockCoordinates I J).symm.toLinearMap.comp B)

theorem hExchangeReindexSingle {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (u v : I) (c : ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.single u v c) = Matrix.single (e u) (e v) c :=
  Matrix.submatrix_single_equiv e.symm e.symm u v c

theorem hExchangeExtensionSingle {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) (u v : I ⊕ I) (c : ℂ) :
    exchangeCoordinateExtension e (Matrix.single u v c) = Matrix.single (Sum.map (e ∘ Sum.inl) (e ∘ Sum.inl) u)
      (Sum.map (e ∘ Sum.inl) (e ∘ Sum.inl) v) c := by
  have hB : Matrix.fromBlocks (Matrix.single u v c)
      (0 : Matrix (I ⊕ I) (J ⊕ J) ℂ) (0 : Matrix (J ⊕ J) (I ⊕ I) ℂ) 0 =
      Matrix.single (.inl u) (.inl v) c := by
    ext (p | p) (q | q) <;> simp [Matrix.fromBlocks, Matrix.single_apply]
  change Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr e e)
    (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumSumSumComm I J I J).symm
      (Matrix.fromBlocks (Matrix.single u v c) 0 0 0)) = _
  rw [hB, hExchangeReindexSingle, hExchangeReindexSingle]
  rcases u with u | u <;> rcases v with v | v <;> rfl

theorem hExchangeMatrixUnits {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F G : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (h : ∀ i j c, F (Matrix.single i j c) = G (Matrix.single i j c)) (M : Matrix I I ℂ) :
    F M = G M := by
  calc
    F M = F (∑ i, ∑ j, Matrix.single i j (M i j)) :=
      congrArg F (Matrix.matrix_eq_sum_single M)
    _ = G (∑ i, ∑ j, Matrix.single i j (M i j)) := by
      simp only [map_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ h i j _))
    _ = G M := congrArg G (Matrix.matrix_eq_sum_single M).symm

theorem hExchangePlaneLeviDifference (b : Fin 2 ↪ Fin s) :
    exchangePlaneLeviLieHom b (exchangeE 0, 0) = minusculeDifferenceRoot (b 1) (b 0) := by
  apply Subtype.ext
  change exchangeCoordinateExtension (exchangePlaneIndexEquiv b)
    (Matrix.single (.inl 1) (.inl 0) (1 : ℂ) - Matrix.single (.inr 0) (.inr 1) 1) = _
  rw [map_sub, hExchangeExtensionSingle, hExchangeExtensionSingle]
  ext (u | u) (v | v) <;> simp [exchangePlaneIndexEquiv_left, minusculeDifferenceRoot,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
    Matrix.single_apply, Matrix.transpose_apply]

theorem hExchangePlaneLeviLong (b : Fin 2 ↪ Fin s) :
    exchangePlaneLeviLieHom b (exchangeE 1, 0) = (1 / 2 : ℂ) • minusculeLongRoot (b 0) := by
  let X := TauCeti.slFinTwoBasis ℂ 0
  have hLine : minusculeLineLieHom (0 : Fin 2) X = (2 : ℂ) • exchangeE 1 := by
    dsimp only [X]
    rw [minusculeLineLieHom_basis]
    apply Subtype.ext
    change Matrix.fromBlocks 0
        (Matrix.single 0 0 (1 : ℂ) + Matrix.single 0 0 1) 0 0 =
      (2 : ℂ) • (Matrix.single (.inl 0) (.inr 0) 1 :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [two_smul]
    ext (u | u) (v | v) <;> simp [Matrix.single_apply, Sum.inr_ne_inl, Sum.inl_ne_inr]
  have hpair : (2 : ℂ) • (exchangeE 1,
      (0 : LieAlgebra.Symplectic.sp (ExchangePlaneComplement b) ℂ)) =
      (minusculeLineLieHom (0 : Fin 2) X, 0) :=
    Prod.ext hLine.symm (smul_zero _)
  have h : (2 : ℂ) • exchangePlaneLeviLieHom b (exchangeE 1, 0) = minusculeLongRoot (b 0) :=
    (map_smul (exchangePlaneLeviLieHom b) (2 : ℂ) (exchangeE 1, 0)).symm.trans
      ((congrArg (exchangePlaneLeviLieHom b) hpair).trans
        ((exchangePlaneLeviLieHom_line b 0 X).trans (minusculeLineLieHom_basis (b 0) 0)))
  rw [one_div, ← h, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem hExchangePlaneLeviReindex {r : ℕ} (π : Equiv.Perm (Fin r)) (e : Fin 2 ↪ Fin r)
    (Y : exchangeLie) :
    symplecticCoordinateLieEquiv π (exchangePlaneLeviLieHom (e.trans π.symm.toEmbedding) (Y, 0)) =
      exchangePlaneLeviLieHom e (Y, 0) := by
  let f := e.trans π.symm.toEmbedding
  apply Subtype.ext
  change (symplecticCoordinateReindex π) (exchangeCoordinateExtension (exchangePlaneIndexEquiv f) Y.val) =
    exchangeCoordinateExtension (exchangePlaneIndexEquiv e) Y.val
  apply hExchangeMatrixUnits ((symplecticCoordinateReindex π).toLinearMap.comp
    (exchangeCoordinateExtension (exchangePlaneIndexEquiv f))) (exchangeCoordinateExtension (exchangePlaneIndexEquiv e)) _ Y.val
  intro i j c
  change Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr π π)
    (exchangeCoordinateExtension (exchangePlaneIndexEquiv f) (Matrix.single i j c)) =
      exchangeCoordinateExtension (exchangePlaneIndexEquiv e) (Matrix.single i j c)
  simp only [hExchangeExtensionSingle, hExchangeReindexSingle]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [f, exchangePlaneIndexEquiv_left]

theorem hExchangeDifferencePositive {n : ℕ} (j k : Fin (n+1)) (hjk : j < k) :
    minusculeDifferenceRoot j k ∈ minusculePositiveAlgebra n := by
  obtain ⟨B, e, H, hcoord, hbase, _, hpos⟩ := exists_minusculePositiveAlgebra n
  have hAdj : StrictAnti (fun j : Fin (n+1) ↦ (minusculeCartanCoordinate j H).re) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro j
    let b := e.symm j.castSucc
    have h := (hbase b.val).mp (B.isPos_of_mem_support b.property)
    change 0 < ((IsKilling.rootSystem (minusculeCartan (I := Fin (n+1)))).root b H).re at h
    rw [hcoord b, show e b = j.castSucc from e.apply_symm_apply _] at h
    have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
    simpa only [minusculeSimpleWeight, Fin.val_castSucc, hj, if_true, Fin.orderSucc_castSucc,
      LinearMap.sub_apply, Complex.sub_re, sub_pos] using h
  rw [hpos]
  apply LieSubmodule.mem_iSup_of_mem
    (minusculeCartanCoordinate j - minusculeCartanCoordinate k :
      Module.Dual ℂ (minusculeCartan (I := Fin (n+1))))
  apply LieSubmodule.mem_iSup_of_mem (show
    0 < ((minusculeCartanCoordinate j - minusculeCartanCoordinate k) H).re from
      sub_pos.mpr (hAdj hjk))
  exact LieModule.weightSpace_le_genWeightSpace _ _ (minusculeDifferenceRoot_weight j k)

end ClassicalFPP.SectionFive.Chamber
