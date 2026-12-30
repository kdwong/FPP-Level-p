import ClassicalFPP.SectionFiveQuaternionicOrdinaryFactorDifferential
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction

/-! Injectivity on the top total weight in the complementary tensor factors. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 2050000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s : ℕ} (lam : Weight s)
private local instance tensorSumGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

abbrev exchangeFibreCartan (e : Fin 2 ↪ Fin s) :=
  ∑ j : ExchangePlaneComplement e,
    (quaternionicSymmetricTensorFactorLieAction lam j.val (TauCeti.slFinTwoBasis ℂ 2))

theorem hExchangeFibreProjectionInjective (e : Fin 2 ↪ Fin s) :
    Set.InjOn (exchangeCoefficientPairProjection lam e)
      {v | exchangeFibreCartan lam e v =
        ((∑ j : ExchangePlaneComplement e, lam j.val : ℕ) : ℂ) • v} := by
  as_aux_lemma =>
    let C := ExchangePlaneComplement e
    let V (j : Fin s) := Sym[ℂ]^(lam j) (ℂ × ℂ)
    let W := ⨂[ℂ] j : Fin s, V j
    let W₂ := ⨂[ℂ] j : Fin 2, V (e j)
    let Wcompact := ⨂[ℂ] j : C, V j.val
    let «η» := PiTensorProduct.tprod ℂ (fun j : C ↦ quaternionicLineComplexHighest (lam j.val))
    let p := exchangeCoefficientPairProjection lam e
    let b := Module.Basis.finTwoProd ℂ
    let B (j : Fin s) (u : Fin (lam j) → Fin 2) : V j :=
      SymmetricPower.tprod ℂ (b ∘ u)
    let J := ∀ j : Fin s, Fin (lam j) → Fin 2
    let v (u : J) : W := PiTensorProduct.tprod ℂ (fun j ↦ B j (u j))
    let H := exchangeFibreCartan lam e
    let top : ℂ := (∑ j : C, lam j.val : ℕ)
    let n (u : Fin 2) : ℕ := if u = 0 then 0 else 1
    let ε (u : Fin 2) : ℂ := 1 - 2 * (n u : ℂ)
    let ν (u : J) : ℂ := ∑ j : C, ∑ k : Fin (lam j.val), ε (u j.val k)
    have hSpan : Submodule.span ℂ (Set.range v) = ⊤ := by
      apply top_unique
      rw [← PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := V)]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      have hx (j : Fin s) : x j ∈ Submodule.span ℂ (Set.range (B j)) := by
        rw [show Submodule.span ℂ (Set.range (B j)) = ⊤ from
          span_symmetricPower_basis_tensors b (lam j)]
        exact Submodule.mem_top
      choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hx j)
      have hex : x = fun j ↦ ∑ u, c j u • B j u := funext (fun j ↦ (hc j).symm)
      rw [hex, (PiTensorProduct.tprod ℂ).map_sum]
      apply Submodule.sum_mem
      intro u _
      rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))
    have hLine (j : Fin s) (u : Fin (lam j) → Fin 2) :
        quaternionicCompactLineSymmetricLieAction (lam j) (TauCeti.slFinTwoBasis ℂ 2) (B j u) =
          (∑ q, ε (u q)) • B j u := by
      let X := TauCeti.slFinTwoBasis ℂ 2
      let D := (LinearEquiv.finTwoArrow ℂ ℂ).conj
        (Matrix.toLinAlgEquiv' (quaternionicCompactLineDefiningMatrix X))
      have hD (q : Fin 2) : D (b q) = ε q • b q := by
        have hX : minusculeLineLieHom (0 : Fin 1) X =
            (minusculeDiagonal (Pi.single (0 : Fin 1) 1)).val :=
          minusculeLineLieHom_basis (0 : Fin 1) 2
        simp only [D, quaternionicCompactLineDefiningMatrix, hX]
        fin_cases q <;> norm_num [b, ε, n, LinearEquiv.conj_apply,
          Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply, quaternionicCompactLineDefiningMatrix,
          minusculeLineLieHom_basis, minusculeDiagonal, SectionFour.symplecticLevi,
          SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.diagonal_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change quaternionicCompactLineSymmetricLieAction (lam j) X
        (SymmetricPower.tprod ℂ (b ∘ u)) = _
      rw [quaternionicCompactLineSymmetricLieAction_derivation, symmetricPowerDerivation_tprod,
        Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro q _
      change SymmetricPower.tprod ℂ (Function.update (b ∘ u) q (D (b (u q)))) =
        ε (u q) • B j u
      rw [hD, (SymmetricPower.tprod ℂ).map_update_smul]
      exact congrArg (fun x ↦ ε (u q) • SymmetricPower.tprod ℂ x)
        (Function.update_eq_self q (b ∘ u))
    have hEigen (u : J) : H (v u) = ν u • v u := by
      change (∑ j : C, quaternionicSymmetricTensorFactorLieAction lam j.val
        (TauCeti.slFinTwoBasis ℂ 2)) (v u) = _
      rw [LinearMap.sum_apply, show ν u • v u = ∑ j : C, (∑ k, ε (u j.val k)) • v u from
        Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      change quaternionicSymmetricTensorFactorLieAction lam j.val (TauCeti.slFinTwoBasis ℂ 2)
        (PiTensorProduct.tprod ℂ (fun k ↦ B k (u k))) = _
      rw [quaternionicSymmetricTensorFactorLieAction_tprod, hLine,
        (PiTensorProduct.tprod ℂ).map_update_smul, Function.update_eq_self]
    have hTop (u : J) (hu : ν u = top) : ∀ j : C, ∀ k, u j.val k = 0 := by
      have hν : ν u = top - 2 * ((∑ j : C, ∑ k, n (u j.val k) : ℕ) : ℂ) := by
        simp only [ν, ε, top, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul, mul_one]
      have hz : ((∑ j : C, ∑ k, n (u j.val k) : ℕ) : ℂ) = 0 := by
        linear_combination (-1 / 2 : ℂ) * (hu - hν)
      have hs : (∑ j : C, ∑ k, n (u j.val k)) = 0 := Nat.cast_eq_zero.mp hz
      intro j k
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hs j (Finset.mem_univ j)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hj k (Finset.mem_univ k)
      by_contra! hk'
      simp [n, hk'] at hk
    let σ : W ≃ₗ[ℂ] W₂ ⊗[ℂ] Wcompact :=
      (PiTensorProduct.reindex ℂ V (exchangePlaneIndexEquiv e).symm).trans
        (PiTensorProduct.tmulEquivDep ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
    let I := σ.symm.toLinearMap.comp ((TensorProduct.mk ℂ W₂ Wcompact).flip «η»)
    have hι (x : ∀ j, V j) :
        σ (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (fun j : Fin 2 ↦ x (e j)) ⊗ₜ[ℂ]
            PiTensorProduct.tprod ℂ (fun j : C ↦ x j.val) := by
      change (PiTensorProduct.tmulEquivDep ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
        (PiTensorProduct.reindex ℂ V (exchangePlaneIndexEquiv e).symm
          (PiTensorProduct.tprod ℂ x)) = _
      exact (congrArg (PiTensorProduct.tmulEquivDep ℂ
        (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
          (PiTensorProduct.reindex_tprod (R := ℂ) (s := V) (exchangePlaneIndexEquiv e).symm x)).trans
        (PiTensorProduct.tmulEquivDep_symm_apply ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))
          (fun j ↦ x (exchangePlaneIndexEquiv e j)))
    have hGen (u : J) (hu : ν u = top) : I (p (v u)) = v u := by
      have hh (j : C) : B j.val (u j.val) = quaternionicLineComplexHighest (lam j.val) := by
        change SymmetricPower.tprod ℂ (b ∘ u j.val) = _
        simp only [Function.comp_def, hTop u hu j, b, Module.Basis.finTwoProd_zero,
          quaternionicLineComplexHighest]
      change I (exchangeCoefficientPairProjection lam e
        (PiTensorProduct.tprod ℂ (fun j ↦ B j (u j)))) = _
      apply σ.injective
      rw [exchangeCoefficientPairProjection_tprod, hι]
      simp only [hh, quaternionicLineFirstCoefficient_highest, Finset.prod_const_one, one_smul]
      exact σ.apply_symm_apply _
    let W₀ := Submodule.span ℂ (Set.range fun u : {u : J // ν u = top} ↦ v u.val)
    let K := ⨆ z ∈ {z : ℂ | z ≠ top}, H.eigenspace z
    have hW₀ : W₀ ≤ H.eigenspace top := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr ((hEigen u.val).trans (congrArg (· • v u.val) u.property))
    have hId : W₀ ≤ (I.comp p - LinearMap.id).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hGen u.val u.property))
    have hAll : W₀ ⊔ K = ⊤ := by
      apply top_unique
      rw [← hSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      by_cases hu : ν u = top
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (ν u)
          (Submodule.mem_iSup_of_mem hu (Module.End.mem_eigenspace_iff.mpr (hEigen u))))
    have hDisjoint : Disjoint (H.eigenspace top) K := by
      exact H.eigenspaces_iSupIndep.disjoint_biSup
        (show top ∉ {z : ℂ | z ≠ top} from fun h ↦ h rfl)
    have hReconstruct (z : W) (hz : H z = top • z) : I (p z) = z := by
      have hm : z ∈ W₀ ⊔ K := by rw [hAll]; exact Submodule.mem_top
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hm
      have hY : y ∈ H.eigenspace top := by
        have hsub := (H.eigenspace top).sub_mem (Module.End.mem_eigenspace_iff.mpr hz) (hW₀ hx)
        rwa [← hxy, add_sub_cancel_left] at hsub
      have hy₀ : y = 0 := Submodule.disjoint_def.mp hDisjoint y hY hy
      rw [hy₀, add_zero] at hxy
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hId (hxy ▸ hx)))
    intro x hx y hy hxy
    exact (hReconstruct x hx).symm.trans ((congrArg I hxy).trans (hReconstruct y hy))

end ClassicalFPP.SectionFive.Chamber
