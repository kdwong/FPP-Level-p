import ClassicalFPP.SectionFiveQuaternionicFirstEndParabolic

/-! The adjoint spectrum of the first split element and the decomposition
of the original real noncompact space. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
universe u
variable (m : ℕ)
local notation "L" => Fin m ⊕ (Fin 1 ⊕ Fin 1)
private abbrev firstEndAmbientLie (r t : ℕ) := ℂ ⊗[ℝ] quaternionicSymplecticRealLie
  (signaturePlaneSign (Fin (r + t)) (Fin r))
private abbrev firstEndCanonicalFrame (r t : ℕ) :=
  LieEquiv.trans (quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (r + t)) (Fin r)) (signaturePlaneSign_square _ _))
    (quaternionicOrdinaryCanonicalLieEquiv r t)
local notation "g" => firstEndAmbientLie
local notation "Φ" => firstEndCanonicalFrame

private local instance (r t : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (r t : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ (g r t) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r)))

local notation "d₁" => quaternionicResidualRegularParameters 1
local notation "q₁" => quaternionicResidualOrdinaryParabolic 1 m d₁
local notation "H₁" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![1]

/-- The bracket of the original real end split element with a real
noncompact direction is an actual original compact tangent vector. -/
theorem quaternionicFirstEndCompactBracket_exists
    (Y : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1)))
    (hY : quaternionicSymplecticCartan (signaturePlaneSign (Fin (1 + m)) (Fin 1))
      (signaturePlaneSign_square (Fin (1 + m)) (Fin 1)) Y = -Y) :
    ∃ Z : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1),
      ⁅H₁, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = quaternionicCompactOriginalTangentInclusion (1 + m) 1 Z := by
  let P₁ := originalQuaternionicSymplecticCartanPair (1 + m) 1
  let H := quaternionicResidualSplitElement 1 m ![1]
  have hH : P₁.theta H = -H := quaternionicResidualSplitElement_theta 1 m ![1]
  have hYP : P₁.theta Y = -Y := hY
  have hk : ⁅H, Y⁆ ∈ P₁.kReal := by
    apply (mem_fixedLieSubalgebra P₁.theta _).mpr
    rw [P₁.theta.map_lie, hH, hYP]
    simp only [neg_lie, lie_neg, neg_neg]
  have hkc : (1 : ℂ) ⊗ₜ[ℝ] ⁅H, Y⁆ ∈ P₁.k := by
    exact ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨⁅H, Y⁆, hk⟩ : P₁.kReal), rfl⟩
  have hrange : (1 : ℂ) ⊗ₜ[ℝ] ⁅H, Y⁆ ∈ P₁.inclusion.range := by
    rw [P₁.range_eq_fixed]
    exact hkc
  obtain ⟨Z, hZ⟩ := hrange
  refine ⟨Z, ?_⟩
  change ⁅H₁, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = P₁.inclusion Z
  exact (by simp only [H, LieAlgebra.ExtendScalars.bracket_tmul, one_mul] :
    ⁅H₁, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = (1 : ℂ) ⊗ₜ[ℝ] ⁅H, Y⁆).trans hZ.symm

private theorem endSplitFrame_matrix :
    ((Φ 1 m) H₁).val = Matrix.diagonal (fun i ↦
      (quaternionicOrdinaryCanonicalSplitEigenvalues 1 m ![1] i : ℂ)) := by
  rw [quaternionicOriginalSplit_canonical]
  change SectionFour.symplecticLeviMatrix (Matrix.diagonal _) = Matrix.diagonal _
  rw [SectionFour.symplecticLeviMatrix, Matrix.diagonal_transpose,
    Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  congr 1
  funext i
  cases i <;> simp [quaternionicOrdinaryCanonicalSplitEigenvalues,
    OrdinaryInduction.splitDiagonalWeights]

/-- Every real eigenvalue of the original end split adjoint action is among
zero, plus or minus one, and plus or minus two. The polynomial assertion
allows root spaces of dimension zero, including residual rank zero. -/
theorem quaternionicFirstEndSplit_eigenvalue_polynomial (r : ℝ) (X : g 1 m)
    (hX : X ≠ 0) (he : ⁅H₁, X⁆ = (r : ℂ) • X) :
    r * (r - 1) * (r + 1) * (r - 2) * (r + 2) = 0 := by
  classical
  let M := ((Φ 1 m) X).val
  let w := fun i ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues 1 m ![1] i : ℂ)
  have hM : M ≠ 0 := by
    intro hz
    apply hX
    apply (Φ 1 m).injective
    apply Subtype.ext
    change M = ((Φ 1 m) (0 : g 1 m)).val
    exact hz.trans (congrArg Subtype.val ((Φ 1 m).map_zero)).symm
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! hz
    apply hM
    ext i j
    exact hz i j
  have hf : (Φ 1 m) ⁅H₁, X⁆ = (r : ℂ) • (Φ 1 m) X :=
    (congrArg (Φ 1 m) he).trans ((Φ 1 m).toLinearEquiv.map_smul (r : ℂ) X)
  rw [(Φ 1 m).map_lie] at hf
  have h := congrArg (fun Y : LieAlgebra.Symplectic.sp L ℂ ↦ Y.val i j) hf
  change (((((Φ 1 m) H₁).val * M) - M * ((Φ 1 m) H₁).val) i j) = (r : ℂ) * M i j at h
  rw [endSplitFrame_matrix m] at h
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have heq : (w i - w j) * M i j = (r : ℂ) * M i j := by
    calc
      _ = w i * M i j - M i j * w j := by ring
      _ = _ := h
  have hr : (r : ℂ) = w i - w j := (mul_right_cancel₀ hij heq).symm
  have hw (a) : w a = 0 ∨ w a = 1 ∨ w a = -1 := by
    rcases a with (z | (a | a)) | (z | (a | a))
    all_goals first | fin_cases a | skip
    all_goals simp [w, quaternionicOrdinaryCanonicalSplitEigenvalues,
      quaternionicOrdinaryCanonicalSplitWeights, OrdinaryInduction.splitDiagonalWeights]
  have hp : (r : ℂ) * ((r : ℂ) - 1) * ((r : ℂ) + 1) * ((r : ℂ) - 2) * ((r : ℂ) + 2) = 0 := by
    rw [hr]
    rcases hw i with hi | hi | hi <;> rcases hw j with hj | hj | hj <;> norm_num [hi, hj]
  exact_mod_cast hp

theorem quaternionicFirstEndSplit_squared_eigenvalue (r : ℝ) (X : g 1 m)
    (hX : X ≠ 0) (he : ⁅H₁, X⁆ = (r : ℂ) • X) :
    (r : ℂ) ^ 2 = 0 ∨ (r : ℂ) ^ 2 = 1 ∨ (r : ℂ) ^ 2 = 4 := by
  have h := quaternionicFirstEndSplit_eigenvalue_polynomial m r X hX he
  simp only [mul_eq_zero, sub_eq_zero] at h
  rcases h with ((((h | h) | h) | h) | h)
  · subst r; norm_num
  · subst r; norm_num
  · have hr : r = -1 := by linarith
    rw [hr]; norm_num
  · subst r; norm_num
  · have hr : r = -2 := by linarith
    rw [hr]; norm_num

/-- The original end Lie algebra is the sum of the three squared-adjoint
eigenspaces with eigenvalues zero, one and four. This quotes the existing
real split eigenspace spanning theorem. -/
theorem quaternionicFirstEndSplit_squared_eigenspaces :
    let D := (LieAlgebra.ad ℂ (g 1 m) H₁) ^ 2
    D.eigenspace 0 ⊔ D.eigenspace 1 ⊔ D.eigenspace 4 = ⊤ := by
  dsimp only
  apply top_unique
  rw [← quaternionicResidualSplit_real_eigenspaces_eq_top 1 m ![1]]
  refine iSup_le fun r ↦ ?_
  intro X hX
  by_cases hz : X = 0
  · subst X
    exact Submodule.zero_mem _
  have he : ⁅H₁, X⁆ = (r : ℂ) • X := Module.End.mem_eigenspace_iff.mp hX
  have hsq : ⁅H₁, ⁅H₁, X⁆⁆ = (r : ℂ) ^ 2 • X := by
    let A := LieAlgebra.ad ℂ (g 1 m) H₁
    change A X = _ at he
    change A (A X) = _
    rw [he, map_smul, he, smul_smul, pow_two]
  have hmem : X ∈ ((LieAlgebra.ad ℂ (g 1 m) H₁) ^ 2).eigenspace ((r : ℂ) ^ 2) :=
    Module.End.mem_eigenspace_iff.mpr (by change ⁅H₁, ⁅H₁, X⁆⁆ = _; exact hsq)
  rcases quaternionicFirstEndSplit_squared_eigenvalue m r X hz he with h | h | h
  · apply Submodule.mem_sup_left
    apply Submodule.mem_sup_left
    simpa only [h] using hmem
  · apply Submodule.mem_sup_left
    apply Submodule.mem_sup_right
    simpa only [h] using hmem
  · apply Submodule.mem_sup_right
    simpa only [h] using hmem

/-- The original end split adjoint satisfies its degree-five polynomial
on the entire original complexified end Lie algebra. -/
theorem quaternionicFirstEndSplit_adjoint_polynomial (X : g 1 m) :
    let adH := LieAlgebra.ad ℂ (g 1 m) H₁
    (adH ^ 5) X - (5 : ℂ) • (adH ^ 3) X + (4 : ℂ) • adH X = 0 := by
  let adH := LieAlgebra.ad ℂ (g 1 m) H₁
  let T : Module.End ℂ (g 1 m) := adH ^ 5 - (5 : ℂ) • adH ^ 3 + (4 : ℂ) • adH
  have hT (c : ℂ) (Y : g 1 m) (hY : adH Y = c • Y) :
      T Y = (c ^ 5 - 5 * c ^ 3 + 4 * c) • Y := by
    change adH (adH (adH (adH (adH Y)))) - (5 : ℂ) • adH (adH (adH Y)) + (4 : ℂ) • adH Y = _
    simp only [hY, map_smul]
    module
  have hle : (⨆ r : ℝ, adH.eigenspace (r : ℂ)) ≤ T.ker := by
    refine iSup_le fun r ↦ ?_
    intro Y hY
    apply LinearMap.mem_ker.mpr
    by_cases hz : Y = 0
    · subst Y
      exact T.map_zero
    have he : adH Y = (r : ℂ) • Y := Module.End.mem_eigenspace_iff.mp hY
    have hp := quaternionicFirstEndSplit_eigenvalue_polynomial m r Y hz he
    have hp' : r ^ 5 - 5 * r ^ 3 + 4 * r = 0 := by
      calc
        _ = r * (r - 1) * (r + 1) * (r - 2) * (r + 2) := by ring
        _ = 0 := hp
    have hc : (r : ℂ) ^ 5 - 5 * (r : ℂ) ^ 3 + 4 * (r : ℂ) = 0 := by exact_mod_cast hp'
    rw [hT _ _ he, hc, zero_smul]
  rw [quaternionicResidualSplit_real_eigenspaces_eq_top 1 m ![1]] at hle
  exact LinearMap.mem_ker.mp (hle (Submodule.mem_top : X ∈ (⊤ : Submodule ℂ (g 1 m))))

set_option maxHeartbeats 2400000 in
/-- Every original real noncompact end direction is a sum of real
noncompact directions of squared split weights zero, one and four.
The zero component commutes with the split element. -/
theorem quaternionicFirstEndSplit_real_noncompact_components
    (Y : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1)))
    (hθ : quaternionicSymplecticCartan (signaturePlaneSign (Fin (1 + m)) (Fin 1))
      (signaturePlaneSign_square (Fin (1 + m)) (Fin 1)) Y = -Y) :
    let H := quaternionicResidualSplitElement 1 m ![1]
    let θ := quaternionicSymplecticCartan _ (signaturePlaneSign_square (Fin (1 + m)) (Fin 1))
    ∃ Y₀ Y₁ Y₂ : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1)),
      Y = Y₀ + Y₁ + Y₂ ∧ θ Y₀ = -Y₀ ∧ θ Y₁ = -Y₁ ∧ θ Y₂ = -Y₂ ∧
      ⁅H, Y₀⁆ = 0 ∧ ⁅H, ⁅H, Y₁⁆⁆ = Y₁ ∧ ⁅H, ⁅H, Y₂⁆⁆ = (4 : ℝ) • Y₂ := by
  intro H θ
  let R := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1))
  let adH : Module.End ℝ R := LieAlgebra.ad ℝ R H
  let D : Module.End ℝ R := adH.comp adH
  let Ac : Module.End ℂ (g 1 m) := LieAlgebra.ad ℂ (g 1 m) H₁
  let j : R →ₗ[ℝ] g 1 m := TensorProduct.mk ℝ ℂ R (1 : ℂ)
  have hj (Z : R) : (quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)) (j Z) = Z.val := by
    change quaternionicSymplecticComplexificationMap _ ((1 : ℂ) ⊗ₜ[ℝ] Z) = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  have hjinj : Function.Injective j := by
    intro Z Z' he
    apply Subtype.ext
    exact (hj Z).symm.trans ((congrArg
      (quaternionicSymplecticComplexification
        (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)) he).trans (hj Z'))
  have hA (Z : R) : j (adH Z) = Ac (j Z) := by
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅H, Z⁆ = ⁅H₁, (1 : ℂ) ⊗ₜ[ℝ] Z⁆
    simp only [H, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  have hp (Z : R) :
      adH (adH (adH (adH (adH Z)))) - (5 : ℝ) • adH (adH (adH Z)) + (4 : ℝ) • adH Z = 0 := by
    apply hjinj
    have hc := quaternionicFirstEndSplit_adjoint_polynomial m (j Z)
    change Ac (Ac (Ac (Ac (Ac (j Z))))) - (5 : ℂ) • Ac (Ac (Ac (j Z))) +
      (4 : ℂ) • Ac (j Z) = 0 at hc
    simpa only [map_add, map_sub, map_smul, map_zero, hA, ofNat_smul_eq_nsmul, map_nsmul] using hc
  have hquint (Z : R) :
      adH (adH (adH (adH (adH Z)))) = (5 : ℝ) • adH (adH (adH Z)) - (4 : ℝ) • adH Z := by
    apply sub_eq_zero.mp
    calc
      _ = adH (adH (adH (adH (adH Z)))) - (5 : ℝ) • adH (adH (adH Z)) + (4 : ℝ) • adH Z := by abel
      _ = 0 := hp Z
  have hcube : D (D (D Y)) = (5 : ℝ) • D (D Y) - (4 : ℝ) • D Y := hquint (adH Y)
  have hH : θ H = -H := quaternionicResidualSplitElement_theta 1 m ![1]
  have hθD (Z : R) : θ (D Z) = D (θ Z) := by
    change θ ⁅H, ⁅H, Z⁆⁆ = ⁅H, ⁅H, θ Z⁆⁆
    simp only [θ.map_lie, hH, neg_lie, lie_neg, neg_neg]
  have hθY : θ Y = -Y := hθ
  have hθ₁ : θ (D Y) = -(D Y) := (hθD Y).trans ((congrArg D hθY).trans (map_neg D Y))
  have hθ₂ : θ (D (D Y)) = -(D (D Y)) :=
    (hθD (D Y)).trans ((congrArg D hθ₁).trans (map_neg D (D Y)))
  let Y₀ := Y - (5 / 4 : ℝ) • D Y + (1 / 4 : ℝ) • D (D Y)
  let Y₁ := (4 / 3 : ℝ) • D Y - (1 / 3 : ℝ) • D (D Y)
  let Y₂ := (1 / 12 : ℝ) • D (D Y) - (1 / 12 : ℝ) • D Y
  refine ⟨Y₀, Y₁, Y₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Y₀, Y₁, Y₂]
    module
  · simp only [Y₀, map_add, map_sub, map_smul, hθ₂, hθ₁, hθY]
    module
  · simp only [Y₁, map_sub, map_smul, hθ₂, hθ₁]
    module
  · simp only [Y₂, map_sub, map_smul, hθ₂, hθ₁]
    module
  · change adH Y₀ = 0
    simp only [Y₀, map_add, map_sub, map_smul]
    change adH Y - (5 / 4 : ℝ) • adH (adH (adH Y)) + (1 / 4 : ℝ) • adH (adH (adH (adH (adH Y)))) = 0
    rw [hquint Y]
    module
  · change D Y₁ = Y₁
    simp only [Y₁, map_sub, map_smul]
    rw [hcube]
    module
  · change D Y₂ = (4 : ℝ) • Y₂
    simp only [Y₂, map_sub, map_smul]
    rw [hcube]
    module

set_option maxHeartbeats 2400000 in
/-- Every original real noncompact end direction is the sum of an
original zero-grade direction, a negative compact tangent, and a positive
radical direction. The compact tangent is obtained from the split brackets
with coefficients one and one half on the two positive squared weights. -/
theorem quaternionicFirstEnd_real_noncompact_decomposition
    (Y : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1)))
    (hθ : quaternionicSymplecticCartan (signaturePlaneSign (Fin (1 + m)) (Fin 1))
      (signaturePlaneSign_square (Fin (1 + m)) (Fin 1)) Y = -Y) :
    ∃ (Q : q₁)
      (K : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1))
      (U : quaternionicResidualOrdinaryRadical 1 m d₁),
      ⁅H₁, Q.val⁆ = 0 ∧
        (1 : ℂ) ⊗ₜ[ℝ] Y = Q.val -
          quaternionicCompactOriginalTangentInclusion (1 + m) 1 K + U.val := by
  obtain ⟨Y₀, Y₁, Y₂, hsum, hθ₀, hθ₁, hθ₂, h₀, h₁, h₂⟩ :=
    quaternionicFirstEndSplit_real_noncompact_components m Y hθ
  let R := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1))
  let t : R →ₗ[ℝ] g 1 m := TensorProduct.mk ℝ ℂ R (1 : ℂ)
  have ht (V : R) : ⁅H₁, t V⁆ = t ⁅quaternionicResidualSplitElement 1 m ![1], V⁆ := by
    simp only [t, TensorProduct.mk_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  have he₀ : ⁅H₁, t Y₀⁆ = 0 := by rw [ht, h₀, map_zero]
  have he₁ : ⁅H₁, ⁅H₁, t Y₁⁆⁆ = t Y₁ := by rw [ht, ht, h₁]
  have he₂ : ⁅H₁, ⁅H₁, t Y₂⁆⁆ = (4 : ℂ) • t Y₂ := by
    rw [ht, ht, h₂, map_smul]
    simp only [ofNat_smul_eq_nsmul]
  let k₁ := quaternionicFirstEndCompactBracket_exists m Y₁ hθ₁
  let k₂ := quaternionicFirstEndCompactBracket_exists m Y₂ hθ₂
  let K₁ := Classical.choose k₁
  let K₂ := Classical.choose k₂
  have hK₁ : ⁅H₁, t Y₁⁆ = quaternionicCompactOriginalTangentInclusion (1 + m) 1 K₁ :=
    Classical.choose_spec k₁
  have hK₂ : ⁅H₁, t Y₂⁆ = quaternionicCompactOriginalTangentInclusion (1 + m) 1 K₂ :=
    Classical.choose_spec k₂
  have hd : d₁ = ![1] := by
    ext i
    fin_cases i
    norm_num [quaternionicResidualRegularParameters]
  have hQ : t Y₀ ∈ q₁ := by
    change t Y₀ ∈ nonnegativeAdjointSubalgebra
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m d₁)
    rw [hd]
    change t Y₀ ∈ (⨆ r : {r : ℝ // 0 ≤ r}, (LieAlgebra.ad ℂ (g 1 m) H₁).eigenspace (r.val : ℂ))
    apply Submodule.mem_iSup_of_mem (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H₁, t Y₀⁆ = ((0 : ℝ) : ℂ) • t Y₀
    rw [Complex.ofReal_zero, zero_smul]
    exact he₀
  have hpos (r : ℝ) (hr : 0 < r) (V : g 1 m)
      (he : ⁅H₁, ⁅H₁, V⁆⁆ = (r : ℂ) ^ 2 • V) :
      (r : ℂ) • V + ⁅H₁, V⁆ ∈ quaternionicResidualOrdinaryRadical 1 m d₁ := by
    change (r : ℂ) • V + ⁅H₁, V⁆ ∈
      (quaternionicResidualOrdinaryRadical 1 m d₁).toSubmodule
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    apply Submodule.mem_iSup_of_mem r
    apply Submodule.mem_iSup_of_mem hr
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m d₁,
      (r : ℂ) • V + ⁅H₁, V⁆⁆ = _
    rw [hd]
    let A := LieAlgebra.ad ℂ (g 1 m) H₁
    change A (A V) = _ at he
    change A ((r : ℂ) • V + A V) = (r : ℂ) • ((r : ℂ) • V + A V)
    rw [map_add, map_smul, he, smul_add, smul_smul, pow_two]
    exact add_comm _ _
  have hU₁ : t Y₁ + ⁅H₁, t Y₁⁆ ∈ quaternionicResidualOrdinaryRadical 1 m d₁ := by
    simpa only [Complex.ofReal_one, one_pow, one_smul] using
      hpos 1 (by norm_num) (t Y₁) (by simpa only [Complex.ofReal_one, one_pow, one_smul] using he₁)
  have hU₂ : (2 : ℂ) • t Y₂ + ⁅H₁, t Y₂⁆ ∈
      quaternionicResidualOrdinaryRadical 1 m d₁ := by
    simpa only [Complex.ofReal_ofNat] using
      hpos 2 (by norm_num) (t Y₂) (by
        simpa only [Complex.ofReal_ofNat, show (2 : ℂ) ^ 2 = 4 by norm_num] using he₂)
  let K := K₁ + (1 / 2 : ℂ) • K₂
  let U := (t Y₁ + ⁅H₁, t Y₁⁆) +
    (1 / 2 : ℂ) • ((2 : ℂ) • t Y₂ + ⁅H₁, t Y₂⁆)
  have hU : U ∈ quaternionicResidualOrdinaryRadical 1 m d₁ :=
    (quaternionicResidualOrdinaryRadical 1 m d₁).add_mem hU₁
      ((quaternionicResidualOrdinaryRadical 1 m d₁).smul_mem _ hU₂)
  refine ⟨⟨t Y₀, hQ⟩, K, ⟨U, hU⟩, he₀, ?_⟩
  change t Y = t Y₀ - quaternionicCompactOriginalTangentInclusion (1 + m) 1 K + U
  rw [hsum, map_add, map_add]
  simp only [K, map_add, map_smul, U, ← hK₁, ← hK₂]
  module

end ClassicalFPP.SectionFive
