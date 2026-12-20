import ClassicalFPP.SectionFourSignFlagRange

/-! Nested exterior coordinates under compact projections. -/

noncomputable section

open Matrix Module TauCeti.Comodule ClassicalFPP.RationalComodule Set.powersetCard
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a b : ℕ}
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "V₀" => Fin n → ℂ
local notation "E" => (⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^b V₀)
local notation "Idx" => Set.powersetCard (Fin n) a × Set.powersetCard (Fin n) b
local notation "c" => centralNativeExteriorTensorDetInverse n a b

private def columnOccupancy (P : Idx) (i : Fin n) : ℕ :=
  (if i ∈ P.1.val then 1 else 0) + (if i ∈ P.2.val then 1 else 0)

private theorem nested_eq_of_columnOccupancy (P Q : Idx) (hQ : Q.2.val ⊆ Q.1.val)
    (h : ∀ i, columnOccupancy P i = columnOccupancy Q i) : P = Q := by
  have hsub : Q.2.val ⊆ P.2.val := by
    intro i hi
    have e := h i
    by_contra hn
    simp only [columnOccupancy, if_pos hi, if_pos (hQ hi), if_neg hn, add_zero] at e
    split_ifs at e <;> omega
  have h₂ : Q.2.val = P.2.val := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Q.2.prop, P.2.prop]
  have h₁ : P.1.val = Q.1.val := by
    ext i
    have e := h i
    simp only [columnOccupancy, h₂, Nat.add_right_cancel_iff] at e
    by_cases hu : i ∈ P.1.val <;> by_cases hv : i ∈ Q.1.val <;> simp_all
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂.symm)

private theorem exteriorPower_map_basis_smul (B : Basis (Fin n) ℂ V₀) (m : ℕ)
    (D : V₀ →ₗ[ℂ] V₀) (z : Fin n → ℂ) (h : ∀ j, D (B j) = z j • B j)
    (S : Set.powersetCard (Fin n) m) :
    exteriorPower.map m D (B.exteriorPower m S) = (∏ i ∈ S.val, z i) • B.exteriorPower m S := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  let f := ofFinEmbEquiv.symm S
  change exteriorPower.ιMulti ℂ m (fun j ↦ D (B (f j))) =
    (∏ i ∈ S.val, z i) • exteriorPower.ιMulti ℂ m (fun j ↦ B (f j))
  simp_rw [h]
  rw [AlternatingMap.map_smul_univ]
  have hS : Finset.univ.map f.toEmbedding = S.val := by
    have e := congrArg Subtype.val (ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, ofFinEmbEquiv_apply, val_ofFinEmb] using e
  rw [← hS, Finset.prod_map]
  rfl

/-- In an eigenbasis of the defining action, a monomial in the exterior
tensor has the product of the eigenvalues on the two columns, multiplied
by the inverse determinant. -/
theorem exteriorTensorDetInverse_atPoint_basis_smul
    (B : Basis (Fin n) ℂ V₀) (p : A →ₐ[ℂ] ℂ) (z : Fin n → ℂ)
    (h : ∀ j, atPoint p (centralNativeCompactDefining n) (B j) = z j • B j)
    (P : Idx) :
    let w := (B.exteriorPower a).tensorProduct (B.exteriorPower b)
    atPoint p (c) (w P) =
      (p ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) *
        (∏ j ∈ P.1.val, z j) * (∏ j ∈ P.2.val, z j)) • w P := by
  intro w
  rw [show w P = B.exteriorPower a P.1 ⊗ₜ[ℂ] B.exteriorPower b P.2 from
    Basis.tensorProduct_apply' _ _ _, exteriorTensorDetInverse_atPoint,
    exteriorPower_map_basis_smul _ _ _ _ h, exteriorPower_map_basis_smul _ _ _ _ h,
    TensorProduct.smul_tmul_smul, smul_smul, mul_assoc]

private def scaleAxis (B : Basis (Fin n) ℂ V₀) (i : Fin n) : V₀ ≃ₗ[ℂ] V₀ :=
  (B.equivFun.trans (LinearEquiv.piCongrRight fun j ↦
    LinearEquiv.smulOfNeZero (K := ℂ) (M := ℂ) (if j = i then 2 else 1) (by split_ifs <;> norm_num))).trans
      B.equivFun.symm

private theorem scaleAxis_basis (B : Basis (Fin n) ℂ V₀) (i j : Fin n) :
    scaleAxis B i (B j) = (if j = i then (2 : ℂ) else 1) • B j := by
  apply B.equivFun.injective
  simp only [scaleAxis, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_smul]
  funext k
  by_cases hk : k = j
  · subst k
    simp [LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply]
  · simp [LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply, hk]

private def scaleAxisPoint (B : Basis (Fin n) ℂ V₀) (i : Fin n) : A →ₐ[ℂ] ℂ :=
  nativePointOfMatrix (Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (scaleAxis B i)))

private theorem atPoint_scaleAxisPoint (B : Basis (Fin n) ℂ V₀) (i : Fin n) (P : Idx) :
    let v := (B.exteriorPower a).tensorProduct (B.exteriorPower b)
    let p := scaleAxisPoint B i
    atPoint p (c) (v P) =
      (p ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) * (2 : ℂ) ^ columnOccupancy P i) • v P := by
  intro v p
  have hlin : atPoint p (centralNativeCompactDefining n) = (scaleAxis B i).toLinearMap := by
    let U := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (scaleAxis B i))
    change atPoint (nativePointOfMatrix U) (centralNativeCompactDefining n) = _
    rw [nativeDefining_atPointOfMatrix]
    exact congrArg Units.val ((Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := ℂ)).apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (scaleAxis B i)))
  have hp (S : Finset (Fin n)) : (∏ j ∈ S, if j = i then (2 : ℂ) else 1) =
      (2 : ℂ) ^ (if i ∈ S then 1 else 0) := by
    rw [Finset.prod_ite_eq']
    split_ifs <;> simp
  rw [show v P = B.exteriorPower a P.1 ⊗ₜ[ℂ] B.exteriorPower b P.2 from
    Basis.tensorProduct_apply' _ _ _, exteriorTensorDetInverse_atPoint, hlin,
    exteriorPower_map_basis_smul _ _ _ _ (scaleAxis_basis B i),
    exteriorPower_map_basis_smul _ _ _ _ (scaleAxis_basis B i),
    TensorProduct.smul_tmul_smul, smul_smul, hp, hp, ← pow_add]
  rfl

/-- A compact endomorphism fixing a nested exterior monomial fixes its
coordinate under transposition. The separate axis scalings distinguish
that monomial from every other pair of subsets of the two given sizes. -/
theorem exteriorTensorDetInverse_nestedCoordinate_comp_eq
    (B : Basis (Fin n) ℂ V₀) (S : Set.powersetCard (Fin n) a) (T : Set.powersetCard (Fin n) b)
    (hTS : T.val ⊆ S.val) (R : E →ₗ[ℂ] E)
    (hR : ∀ (p : A →ₐ[ℂ] ℂ) x, R (atPoint p (c) x) = atPoint p (c) (R x))
    (hfix : R (B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T) =
      B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T) :
    let v := (B.exteriorPower a).tensorProduct (B.exteriorPower b)
    (v.coord (S, T)).comp R = v.coord (S, T) := by
  classical
  intro v
  let Q : Idx := (S, T)
  let ℓ := v.coord Q
  have hQ : R (v Q) = v Q := by
    simpa only [v, Q, Basis.tensorProduct_apply'] using hfix
  apply v.ext
  intro P
  change ℓ (R (v P)) = ℓ (v P)
  by_cases he : P = Q
  · subst P
    rw [hQ]
  have hi : ∃ i, columnOccupancy P i ≠ columnOccupancy Q i := by
    by_contra! h
    exact he (nested_eq_of_columnOccupancy P Q hTS h)
  obtain ⟨i, hi⟩ := hi
  let p := scaleAxisPoint B i
  let z : ℂ := p ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A)
  have hz : z ≠ 0 :=
    (Units.map p.toMonoidHom ((GroupLike.toUnits ℂ) (centralNativeDeterminant n)⁻¹)).ne_zero
  let c₀ : TauCeti.Comodule ℂ A E := (c)
  let D : E →ₗ[ℂ] E := atPoint (V := E) p c₀
  have hD (j : Idx) : D (v j) = (z * (2 : ℂ) ^ columnOccupancy j i) • v j :=
    atPoint_scaleAxisPoint B i j
  have hℓ : ℓ.comp D = (z * (2 : ℂ) ^ columnOccupancy Q i) • ℓ := by
    apply v.ext
    intro j
    change ℓ (D (v j)) = (z * (2 : ℂ) ^ columnOccupancy Q i) • ℓ (v j)
    rw [hD, map_smul]
    by_cases hj : j = Q
    · rw [hj]
    · simp [ℓ, Basis.coord_apply, Basis.repr_self, hj]
  have hh := congrArg ℓ (hR p (v P))
  change ℓ (R (D (v P))) = (ℓ.comp D) (R (v P)) at hh
  rw [hD, map_smul, map_smul, hℓ, LinearMap.smul_apply] at hh
  have hdiff : (z * (2 : ℂ) ^ columnOccupancy P i) ≠ z * (2 : ℂ) ^ columnOccupancy Q i := by
    intro h
    have hnat : (2 : ℕ) ^ columnOccupancy P i = (2 : ℕ) ^ columnOccupancy Q i := by
      exact_mod_cast (mul_left_cancel₀ hz h)
    exact hi (Nat.pow_right_injective (by decide : 2 ≤ 2) hnat)
  have hfzero : ℓ (R (v P)) = 0 := by
    by_contra h
    exact hdiff (mul_right_cancel₀ h hh)
  rw [hfzero]
  symm
  simp [ℓ, Basis.coord_apply, Basis.repr_self, he]

end ClassicalFPP.SectionFour
