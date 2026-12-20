import ClassicalFPP.SectionSixCompactCoordinates

/-! Roots of the original compact algebra from its diagonal matrix Cartan. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

variable {H M J : Type*} [LieRing H] [LieAlgebra ℂ H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module ℂ M] [LieRingModule H M] [LieModule ℂ H M]
  [Fintype J] [DecidableEq J]

theorem matrix_genWeight_lie_eq_smul (F : M →ₗ[ℂ] Matrix J J ℂ)
    (hFinj : Function.Injective F) (w : J → H →ₗ[ℂ] ℂ)
    (hF : ∀ T x i j, F ⁅T, x⁆ i j = (w i T - w j T) * F x i j)
    (χ : H → ℂ) (x : M) (hx : x ∈ genWeightSpace M χ) (T : H) :
    ⁅T, x⁆ = χ T • x := by
  apply hFinj
  ext i j
  rw [hF, map_smul]
  change (w i T - w j T) * F x i j = χ T * F x i j
  by_cases hij : F x i j = 0
  · rw [hij, mul_zero, mul_zero]
  · rw [matrix_genWeight_entry F w hF χ x hx i j hij T]

end Weights

section Roots

variable {M J : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  [Fintype J] [DecidableEq J]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]
  (opp : J → J) (ho : Function.Involutive opp) (c : J → Bool)
  (F : M →ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
  (hFinj : Function.Injective F)
  (w : J → Module.Dual ℂ h)
  (hdiag : ∀ T : h, (F T.val).val = Matrix.diagonal (fun i ↦ w i T))

include hdiag in
theorem pairedCartan_bracket_entry (T : h) (X : M) (i j : J) :
    (F ⁅T.val, X⁆).val i j = (w i T - w j T) * (F X).val i j := by
  rw [F.map_lie]
  change ⁅(F T.val).val, (F X).val⁆ i j = _
  rw [hdiag]
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

include ho hFinj hdiag in
theorem compactRoot_matrix_entries
    (hfixed : ∀ X : M, matrixTheta c (F X).val = (F X).val) (α : h.root) :
    ∃ i j, c i = c j ∧ i ≠ opp j ∧ w i - w j ≠ 0 ∧ α.val.toLinear = w i - w j := by
  let f : M →ₗ[ℂ] Matrix J J ℂ :=
    (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)).incl.toLinearMap.comp F.toLinearMap
  have hf : Function.Injective f := fun x y he ↦ hFinj (Subtype.ext he)
  have hb : ∀ T x i j, f ⁅T, x⁆ i j = (w i T - w j T) * f x i j :=
    fun T x i j ↦ pairedCartan_bracket_entry h opp F w hdiag T x i j
  obtain ⟨X, _, i, j, hij, he⟩ := exists_matrix_weight_entry f hf w hb α.val
  have hcolor : c i = c j := by
    by_contra hc
    exact hij ((matrixTheta_eq_self_iff c (F X).val).mp (hfixed X) i j hc)
  have hop : i ≠ opp j := by
    rintro rfl
    have ha := (mem_orthogonalPairingLieAlgebra_iff opp ho (F X).val).mp (F X).property (opp j) j
    rw [ho j] at ha
    have hz : (2 : ℂ) * (F X).val (opp j) j = 0 := by
      simpa only [two_mul] using eq_neg_iff_add_eq_zero.mp ha
    exact hij ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hchar : α.val.toLinear = w i - w j := by
    ext T
    exact he T
  have hne : w i - w j ≠ 0 := by
    intro hz
    have hα : α.val.IsNonZero := by
      simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using α.property
    apply hα
    funext T
    have ht := LinearMap.congr_fun (hchar.trans hz) T
    exact ht
  exact ⟨i, j, hcolor, hop, hne, hchar⟩

include hFinj hdiag in
theorem compactRoot_of_matrix_unit
    (hlift : ∀ i j, c i = c j → ∃ X : M, F X = orthogonalPairingRootVector opp ho i j)
    (i j : J) (hc : c i = c j) (hop : i ≠ opp j) (hne : w i - w j ≠ 0) :
    ∃ α : h.root, α.val.toLinear = w i - w j := by
  obtain ⟨X, hX⟩ := hlift i j hc
  have hX0 : X ≠ 0 := by
    intro hz
    have he : orthogonalPairingRootVector opp ho i j = 0 := by
      rw [← hX, hz, map_zero]
    exact orthogonalPairingRootVector_ne_zero opp ho i j hop he
  have heig : X ∈ weightSpace M ((w i - w j) : h → ℂ) := by
    rw [mem_weightSpace]
    intro T
    have ha : ∀ k, w (opp k) T = -w k T := by
      have hk := (mem_orthogonalPairingLieAlgebra_iff opp ho (F T.val).val).mp
        (F T.val).property
      intro k
      have he := hk k k
      rw [hdiag] at he
      simpa only [Matrix.diagonal_apply_eq] using he
    have hT : F T.val = orthogonalPairingDiagonal opp ho (fun k ↦ w k T) ha :=
      Subtype.ext (hdiag T)
    apply hFinj
    change F ⁅T.val, X⁆ = F (((w i - w j) T) • X)
    rw [F.map_lie, map_smul, hX, hT, lie_orthogonalPairingDiagonal_rootVector]
    rfl
  let χ : Weight ℂ h M := ⟨w i - w j, fun hz ↦ hX0 (by
    simpa only [hz, LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace M
      ((w i - w j) : h → ℂ) heig)⟩
  have hχ : χ.IsNonZero := by
    intro hz
    apply hne
    ext T
    exact congrFun hz T
  exact ⟨⟨χ, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ,
    true_and] using hχ⟩, rfl⟩

include hFinj hdiag in
theorem compactRoot_range_eq_matrix_differences
    (hfixed : ∀ X : M, matrixTheta c (F X).val = (F X).val)
    (hlift : ∀ i j, c i = c j → ∃ X : M, F X = orthogonalPairingRootVector opp ho i j) :
    Set.range (fun α : h.root ↦ α.val.toLinear) =
      {ν | ∃ i j, c i = c j ∧ i ≠ opp j ∧ ν ≠ 0 ∧ ν = w i - w j} := by
  ext ν
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨i, j, hc, hop, hne, he⟩ :=
      compactRoot_matrix_entries h opp ho c F hFinj w hdiag hfixed α
    exact ⟨i, j, hc, hop, by
      change α.val.toLinear ≠ 0
      rw [he]
      exact hne, he⟩
  · rintro ⟨i, j, hc, hop, hne, rfl⟩
    exact compactRoot_of_matrix_unit h opp ho c F hFinj w hdiag hlift i j hc hop hne

end Roots

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)

theorem signature_compact_root_range
    (hθ : P.theta = signatureRealCartan E I F K)
    (w : OrthogonalCompactIndex E I F K → Module.Dual ℂ D.h)
    (hdiag : ∀ T : D.h, (signatureCompactLieHom E I F K P T.val).val =
      Matrix.diagonal (fun i ↦ w i T)) :
    Set.range (fun α : D.h.root ↦ α.val.toLinear) =
      {ν | ∃ i j, orthogonalRowColor E I F K i = orthogonalRowColor E I F K j ∧
        i ≠ orthogonalCompactOpposite E I F K j ∧ ν ≠ 0 ∧ ν = w i - w j} := by
  exact compactRoot_range_eq_matrix_differences D.h _
    (orthogonalCompactOpposite_involutive E I F K) _ (signatureCompactLieHom E I F K P)
    (signatureCompactLieHom_injective E I F K P) w hdiag
    (signatureCompactLieHom_theta E I F K P hθ) (signatureCompact_rootVector_lift E I F K P hθ)

end ClassicalFPP.SectionSix
