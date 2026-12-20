import ClassicalFPP.SectionFourMovingSign
import ClassicalFPP.CartanGradingEigenspaces

/-! The infinitesimal split character for the moving sign deformation. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section SymplecticMatrix

variable {I : Type} [Fintype I] [LinearOrder I]

local notation "𝔰" => LieAlgebra.Symplectic.sp I ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "κ" => killingForm ℂ 𝔰

/-- The diagonal coroot of the long root on a single symplectic axis. -/
def symplecticAxisCoroot (i : I) : 𝔰 := symplecticLevi (Matrix.single i i 1)

/-- Pairing with a long coroot is a scalar multiple of extraction of the
corresponding diagonal entry. The scalar is the square length of the
coroot. -/
theorem killingForm_symplecticAxisCoroot (X : 𝔰) (i : I) :
    κ X (symplecticAxisCoroot i) =
      X.val (.inl i) (.inl i) * κ (symplecticAxisCoroot i) (symplecticAxisCoroot i) := by
  let p : I ⊕ I := .inl i
  let q : I ⊕ I := .inr i
  let B : symmetricMatrices I := ⟨Matrix.single i i 1, by
    change (Matrix.single i i (1 : ℂ)).transpose = _
    rw [Matrix.transpose_single]⟩
  let E := symplecticUpper B
  let F := symplecticLower B
  let H := symplecticAxisCoroot i
  have hpq : p ≠ q := Sum.inl_ne_inr
  have hE : E.val = Matrix.single p q 1 := by
    ext a b
    cases a <;> cases b <;> simp [E, B, p, q, symplecticUpper, Matrix.single]
  have hF : F.val = Matrix.single q p 1 := by
    ext a b
    cases a <;> cases b <;> simp [F, B, p, q, symplecticLower, Matrix.single]
  have hEF : ⁅E, F⁆ = H := by
    apply Subtype.ext
    change Matrix.fromBlocks (0 : Matrix I I ℂ) B.val 0 0 * Matrix.fromBlocks 0 0 B.val 0 -
      Matrix.fromBlocks 0 0 B.val 0 * Matrix.fromBlocks 0 B.val 0 0 =
      symplecticLeviMatrix (Matrix.single i i 1)
    simp only [B, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      Matrix.single_mul_single_same, mul_one, symplecticLeviMatrix, Matrix.transpose_single]
    ext (a | a) (b | b) <;> simp
  have hdiag (Y : 𝔰) : Y.val q q = -Y.val p p := by
    exact congrArg (fun A : Matrix I I ℂ ↦ A i i) (symplectic_diagonal_blocks Y)
  have hXY (Y : 𝔰) : (⁅Y, E⁆ : 𝔰).val p q = 2 * Y.val p p := by
    change (Y.val * E.val - E.val * Y.val) p q = _
    rw [hE, Matrix.sub_apply, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, hdiag]
    ring
  have hFF (Y : 𝔰) : ⁅F, ⁅F, Y⁆⁆ = (-2 * Y.val p q : ℂ) • F := by
    have hF₂ : F.val * F.val = 0 := by
      rw [hF, Matrix.single_mul_single_of_ne 1 q p q hpq]
    have hFYF : F.val * Y.val * F.val = Y.val p q • F.val := by
      rw [hF, Matrix.single_mul_mul_single]
      simp [Matrix.smul_single, smul_eq_mul]
    apply Subtype.ext
    change F.val * (F.val * Y.val - Y.val * F.val) -
      (F.val * Y.val - Y.val * F.val) * F.val = (-2 * Y.val p q : ℂ) • F.val
    calc
      _ = (F.val * F.val) * Y.val + Y.val * (F.val * F.val) -
          (F.val * Y.val * F.val + F.val * Y.val * F.val) := by noncomm_ring
      _ = _ := by rw [hF₂, hFYF, zero_mul, mul_zero]; module
  have hFE : ⁅F, ⁅F, E⁆⁆ = (-2 : ℂ) • F := by
    rw [hFF, hE]
    simp
  have hFpair (Y : 𝔰) : κ Y F = Y.val p q * κ E F := by
    have he : κ ⁅F, ⁅F, Y⁆⁆ E = κ Y ⁅F, ⁅F, E⁆⁆ := by
      change LieModule.traceForm ℂ 𝔰 𝔰 ⁅F, ⁅F, Y⁆⁆ E = _
      rw [LieModule.traceForm_apply_lie_apply', LieModule.traceForm_apply_lie_apply', neg_neg]
    rw [hFF, hFE, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      LieModule.traceForm_comm ℂ 𝔰 𝔰 F E] at he
    linear_combination he / 2
  have hHpair (Y : 𝔰) : κ Y H = (2 * Y.val p p) * κ E F := by
    rw [← hEF]
    change LieModule.traceForm ℂ 𝔰 𝔰 Y ⁅E, F⁆ = _
    rw [← LieModule.traceForm_apply_lie_apply]
    change κ ⁅Y, E⁆ F = _
    rw [hFpair, hXY]
  have hH : H.val p p = 1 := by simp [H, p, symplecticAxisCoroot, symplecticLevi,
    symplecticLeviMatrix]
  change κ X H = X.val p p * κ H H
  rw [hHpair X, hHpair H, hH]
  ring

theorem killingForm_symplecticAxisCoroot_ne_zero [IsKilling ℂ 𝔰] (i : I) :
    κ (symplecticAxisCoroot i) (symplecticAxisCoroot i) ≠ 0 := by
  intro h
  have hz : symplecticAxisCoroot i = 0 :=
    (IsKilling.killingForm_nondegenerate ℂ 𝔰).1 _ (by
      intro X
      change LieModule.traceForm ℂ 𝔰 𝔰 (symplecticAxisCoroot i) X = 0
      rw [LieModule.traceForm_comm]
      change κ X (symplecticAxisCoroot i) = 0
      rw [killingForm_symplecticAxisCoroot, h, mul_zero])
  simpa [symplecticAxisCoroot, symplecticLevi, symplecticLeviMatrix] using
    congrArg (fun X : 𝔰 ↦ X.val (.inl i) (.inl i)) hz

end SymplecticMatrix

section OrdinaryProjection

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance (n : ℕ) : IsKilling ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) :=
  (symplecticComplexification (I := Fin n)).isKilling

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "Φ" => centralRealSplitCoordinates s hs
local notation "axis" => signOrdinaryLineAxis s hs

/-- On an unpaired line, the split coordinate of the Killing-orthogonal
projection is the original diagonal entry in the real mixed Cartan
frame. In particular the formula holds for the ordinary parabolic chosen
in the prescribed quotient of Lemma 4.4. -/
theorem centralSignSplitProjection_apply_geometry
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (q : L) (X : g) :
    centralSignSplitProjection hs hpos η hη hlen hform q.val (J.splitProjection X) =
      (Φ X).val (.inl (axis q)) (.inl (axis q)) := by
  let d := (centralSplitFunctionEquiv s hs).symm (Pi.single q.val (1 : ℝ))
  let H := centralOriginalRealSplitElement s hs hpos η hη hlen hform d
  have hcoord (i : Fin r) : (centralSplitAxis s hs i = q.val) ↔ i = axis q := by
    rw [centralSplitAxis_eq_iff]
    exact or_iff_left_of_imp fun h ↦ (not_lt_of_ge q.property h.1).elim
  have hd : (fun i ↦ (d.val i : ℂ)) = Pi.single (axis q) 1 := by
    funext i
    change (((Pi.single q.val (1 : ℝ) : Fin (r - s) → ℝ) (centralSplitAxis s hs i) : ℝ) : ℂ) = _
    by_cases hi : i = axis q
    · rw [(hcoord i).mpr hi, hi]
      simp
    · simp [mt (hcoord i).mp hi, hi]
  have hH : Φ ((G).splitInclusion H) = symplecticAxisCoroot (axis q) := by
    apply Subtype.ext
    change (Φ ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val = _
    rw [centralRealSplitCoordinates_split, hd]
    rw [Matrix.diagonal_single]
    simp [symplecticAxisCoroot, symplecticLevi, symplecticLeviMatrix, Matrix.transpose_single]
  have he := J.splitProjection_orthogonal X H
  rw [← killingForm_of_equiv_apply Φ X ((G).splitInclusion H),
    ← killingForm_of_equiv_apply Φ ((G).splitInclusion (J.splitProjection X)) ((G).splitInclusion H),
    hH, killingForm_symplecticAxisCoroot (Φ X),
    killingForm_symplecticAxisCoroot (Φ ((G).splitInclusion (J.splitProjection X)))] at he
  exact (mul_right_cancel₀ (killingForm_symplecticAxisCoroot_ne_zero (axis q)) he).symm

/-- The differential of the ordinary inducing character changes by
the sum of the real mixed diagonal entries on the moving lines. -/
theorem centralMovingLineDirection_differential
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (ν : Module.Dual ℂ (G).splitSpace) (E : Finset L) (v : ℂ)
    (X : J.data.outer.parabolicData.parabolic) :
    (J.data.outerSplit.character (ν + v • centralMovingLineDirection hs hpos η hη hlen hform E)).differential X =
      (J.data.outerSplit.character ν).differential X +
        v * ∑ q ∈ E, (Φ X.val).val (.inl (axis q)) (.inl (axis q)) := by
  have hsum : centralMovingLineDirection hs hpos η hη hlen hform E (J.splitProjection X.val) =
      ∑ q ∈ E, (Φ X.val).val (.inl (axis q)) (.inl (axis q)) := by
    unfold centralMovingLineDirection
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun q _ ↦
      centralSignSplitProjection_apply_geometry hs hpos η hη hlen hform J q X.val
  rw [J.data.outerSplit.differential, J.data.outerSplit.differential, J.outer_split]
  change ν (J.splitProjection X.val) +
    v * centralMovingLineDirection hs hpos η hη hlen hform E (J.splitProjection X.val) = _
  rw [hsum]

/-- On an unpaired axis the real mixed change of basis is the real
rotation through a quarter of a right angle. The resulting split
diagonal entry is half the sum of the two original off-diagonal entries. -/
theorem centralRealSplitCoordinates_line_diagonal (q : L) (X : g) :
    (Φ X).val (.inl (axis q)) (.inl (axis q)) =
      ((symplecticComplexification X).val (.inl (axis q)) (.inr (axis q)) +
       (symplecticComplexification X).val (.inr (axis q)) (.inl (axis q))) / 2 := by
  let i := axis q
  let P := centralPairedMatrix s hs
  let P₁ : Matrix (Fin r) (Fin r) ℂ := P.map (algebraMap ℝ ℂ)
  let c : ℂ := RealMixedCartan.coefficient
  let A := (symplecticComplexification X).val
  have hip : centralPairedAxes s hs i = i := by
    change centralPairedAxes s hs (centralSplitAxisRepresentative s q.val) = _
    have hq : ¬ ((centralSplitAxisRepresentative s q.val).val < s ∨
        r - s ≤ (centralSplitAxisRepresentative s q.val).val) := by
      change ¬ (q.val.val < s ∨ r - s ≤ q.val.val)
      have hq := q.property
      have hlt := q.val.isLt
      omega
    rw [centralPairedAxes_apply, if_neg hq]
    rfl
  have hrow (k : Fin r) : P₁ i k = (1 : Matrix (Fin r) (Fin r) ℂ) i k := by
    change ((centralPairedMatrix s hs i k : ℝ) : ℂ) = _
    rw [centralPairedMatrix_entry, hip, Matrix.one_apply]
    split_ifs <;> simp
  have hcol (k : Fin r) : P₁ k i = (1 : Matrix (Fin r) (Fin r) ℂ) k i := by
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M i k)
      (centralPairedMatrix_transpose s hs)
    change P k i = P i k at h
    simpa [P₁, h, Matrix.one_apply, eq_comm] using hrow k
  have hleft (M : Matrix (Fin r) (Fin r) ℂ) : (P₁ * M) i i = M i i := by
    conv_lhs => rw [Matrix.mul_apply]; simp only [hrow]
    rw [← Matrix.mul_apply, Matrix.one_mul]
  have hright (M : Matrix (Fin r) (Fin r) ℂ) : (M * P₁) i i = M i i := by
    conv_lhs => rw [Matrix.mul_apply]; simp only [hcol]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  have hchange : (RealMixedCartan.change P).map (algebraMap ℝ ℂ) =
      c • Matrix.fromBlocks 1 (-P₁) P₁ 1 := by
    ext (a | a) (b | b) <;> by_cases h : a = b <;>
      simp [RealMixedCartan.change, c, P₁, h]
  have hreverse : (RealMixedCartan.reverse P).map (algebraMap ℝ ℂ) =
      c • Matrix.fromBlocks 1 P₁ (-P₁) 1 := by
    ext (a | a) (b | b) <;> by_cases h : a = b <;>
      simp [RealMixedCartan.reverse, c, P₁, h]
  have hc : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, RealMixedCartan.coefficient_squared]
    norm_num
  have hdiag : A.toBlocks₂₂ i i = -A.toBlocks₁₁ i i := by
    simpa using congrArg (fun D : Matrix (Fin r) (Fin r) ℂ ↦ D i i)
      (symplectic_diagonal_blocks (symplecticComplexification X))
  rw [centralRealSplitCoordinates_matrix, centralRealCartanChange, RealMixedCartan.element_inverse]
  change (((RealMixedCartan.reverse P).map (algebraMap ℝ ℂ) * A) *
    (RealMixedCartan.change P).map (algebraMap ℝ ℂ)) (.inl i) (.inl i) = _
  rw [hchange, hreverse, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc,
    ← Matrix.fromBlocks_toBlocks A, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, hright, hleft,
    smul_eq_mul]
  change (1 / 2 : ℂ) * (A.toBlocks₁₁ i i + A.toBlocks₂₁ i i +
    (A.toBlocks₁₂ i i + A.toBlocks₂₂ i i)) = (A.toBlocks₁₂ i i + A.toBlocks₂₁ i i) / 2
  rw [hdiag]
  ring

end OrdinaryProjection

section NativeCoordinates

variable (r : ℕ)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "𝔰" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "N" => (originalNativeSymplecticMatrixCoordinates r).lie

private theorem original_matrix_of_native (Y : 𝔰) :
    (symplecticComplexification ((N).symm Y)).val =
      symplecticCayleyMatrix (Fin r) * (symplecticPhaseLieEquiv Y).val *
        symplecticCayleyInverse (Fin r) := by
  let X := symplecticComplexification ((N).symm Y)
  have h : symplecticPhaseLieEquiv (symplecticCayley X) = Y := (N).apply_symm_apply Y
  have h' : symplecticCayley X = symplecticPhaseLieEquiv Y := by
    rw [← h, symplecticPhaseLieEquiv_involutive]
  rw [← h', symplecticCayley_apply]
  change X.val = symplecticCayleyMatrix (Fin r) *
    (symplecticCayleyInverse (Fin r) * X.val * symplecticCayleyMatrix (Fin r)) *
      symplecticCayleyInverse (Fin r)
  calc
    _ = (symplecticCayleyMatrix (Fin r) * symplecticCayleyInverse (Fin r)) *
        X.val * (symplecticCayleyMatrix (Fin r) * symplecticCayleyInverse (Fin r)) := by
      rw [symplecticCayley_mul_inverse, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem original_matrix_of_native_lower (B : symmetricMatrices (Fin r)) :
    (symplecticComplexification ((N).symm (symplecticLower B))).val =
      Matrix.fromBlocks (-Complex.I • B.val) (-B.val) (-B.val) (Complex.I • B.val) := by
  rw [original_matrix_of_native, symplecticPhaseLieEquiv_lower]
  change symplecticCayleyMatrix (Fin r) *
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℂ) (-B.val) 0 0 *
      symplecticCayleyInverse (Fin r) = _
  simp [symplecticCayleyMatrix, symplecticCayleyInverse, Matrix.fromBlocks_multiply,
    smul_smul, ← neg_smul, Complex.I_mul_I]
  exact neg_one_smul ℂ B.val

private theorem original_matrix_of_native_upper (B : symmetricMatrices (Fin r)) :
    (symplecticComplexification ((N).symm (symplecticUpper B))).val =
      Matrix.fromBlocks ((Complex.I / 4) • B.val) ((-1 / 4 : ℂ) • B.val)
        ((-1 / 4 : ℂ) • B.val) ((-Complex.I / 4) • B.val) := by
  rw [original_matrix_of_native, symplecticPhaseLieEquiv_upper]
  change symplecticCayleyMatrix (Fin r) *
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℂ) 0 (-B.val) 0 *
      symplecticCayleyInverse (Fin r) = _
  simp [symplecticCayleyMatrix, symplecticCayleyInverse, Matrix.fromBlocks_multiply,
    smul_smul, ← neg_smul]
  ring_nf
  simp [Complex.I_sq, neg_div, one_div]

end NativeCoordinates

private theorem originalCompact_matrix_skew {r : ℕ}
    (X : (originalSymplecticCartanPair r).k) :
    -(symplecticComplexification X.val).val.transpose = (symplecticComplexification X.val).val := by
  have h := (cartan_compact_iff_theta_fixed (P := originalSymplecticCartanPair r) X.val).mp X.property
  have he := symplecticComplexification_theta (originalSymplecticCartanPair r).theta
    (fun _ ↦ rfl) X.val
  rw [h] at he
  exact he.symm

section TangentSum

variable {r : ℕ}
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "P₀" => originalSymplecticCartanPair r
local notation "θ" => complexificationLieEquiv (P₀).theta

private theorem original_tangent_sum_of_grading
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hθ : θ H.val = -H.val) (Q : Submodule ℂ g)
    (hQ : ∀ z : ℂ, 0 ≤ z.re → (LieAlgebra.ad ℂ g H.val).eigenspace z ≤ Q) :
    Q ⊔ (P₀).k.toSubmodule = ⊤ := by
  have hθmatrix (X : g) := symplecticComplexification_theta (P₀).theta (fun _ ↦ rfl) X
  have hinv (X : g) : θ (θ X) = X := by
    apply (symplecticComplexification (I := Fin r)).injective
    apply Subtype.ext
    change (symplecticComplexification (θ (θ X))).val = (symplecticComplexification X).val
    rw [hθmatrix, hθmatrix, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]
  apply top_unique
  have htop := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ h g)
  simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at htop
  rw [← htop]
  refine iSup_le fun α X hX ↦ ?_
  have hx : ⁅H.val, X⁆ = α H • X := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
  by_cases ha : 0 ≤ (α H).re
  · exact Submodule.mem_sup.mpr
      ⟨X, hQ (α H) ha (Module.End.mem_eigenspace_iff.mpr hx), 0, zero_mem _, add_zero _⟩
  · have hx' : ⁅H.val, θ X⁆ = (-α H) • θ X := by
      have he := congrArg (fun y : g ↦ θ y) hx
      rw [LieEquiv.map_lie, hθ, neg_lie, map_smul] at he
      rw [neg_smul, ← he, neg_neg]
    have hp : θ X ∈ Q := hQ (-α H) (by simpa using le_of_lt (lt_of_not_ge ha))
      (Module.End.mem_eigenspace_iff.mpr hx')
    have hk : X + θ X ∈ (P₀).k := by
      apply (cartan_compact_iff_theta_fixed (P := P₀) _).mpr
      rw [map_add, hinv, add_comm]
    exact Submodule.mem_sup.mpr ⟨-θ X, Q.neg_mem hp, X + θ X, hk, by abel⟩

end TangentSum

section CentralNativeEvaluation

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "N" => (originalNativeSymplecticMatrixCoordinates r).lie
local notation "axis" => signOrdinaryLineAxis s hs

/-- The parabolic chosen in the prescribed central ordinary induction
and the original compact Lie algebra span the ambient Lie algebra. -/
theorem centralOrdinaryParabolic_tangent_sum
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.data.outer.parabolicData.parabolic.toSubmodule ⊔
      (originalSymplecticCartanPair r).k.toSubmodule = ⊤ := by
  let _ := (G).isCartan
  apply original_tangent_sum_of_grading (G).cartan J.ordinaryGrading
  · rw [← (G).theta_include, J.ordinaryGrading_noncompact]
    rfl
  · intro z hz
    rw [J.outer_parabolic]
    exact cartanGrading_nonnegative_eigenspace_le _ _ z hz

/-- The extension of the moving split character to the ambient Lie
algebra annihilates the compact Lie algebra. -/
theorem centralMovingLineDirection_compact_zero
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (E : Finset L) (X : (originalSymplecticCartanPair r).k) :
    centralMovingLineDirection hs hpos η hη hlen hform E (J.splitProjection X.val) = 0 := by
  unfold centralMovingLineDirection
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro q _
  rw [centralSignSplitProjection_apply_geometry, centralRealSplitCoordinates_line_diagonal]
  have h := congrArg (fun A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦
    A (.inl (axis q)) (.inr (axis q))) (originalCompact_matrix_skew X)
  simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
  rw [← h, neg_add_cancel, zero_div]

/-- The moving split functional takes real values on the original real Lie algebra. -/
theorem centralMovingLineDirection_real
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (E : Finset L) (X : LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    centralMovingLineDirection hs hpos η hη hlen hform E
        (J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] X)) =
      ((∑ q ∈ E, (X.val (.inl (axis q)) (.inr (axis q)) +
        X.val (.inr (axis q)) (.inl (axis q))) / 2 : ℝ) : ℂ) := by
  unfold centralMovingLineDirection
  rw [LinearMap.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [centralSignSplitProjection_apply_geometry, centralRealSplitCoordinates_line_diagonal,
    symplecticComplexification_tmul, one_smul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_ofNat] <;> rfl

/-- In native coordinates the moving central character on the negative
noncompact summand is minus the sum of the symmetric-matrix diagonal
entries at the moving real lines. -/
theorem centralMovingLineDirection_native_lower
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (E : Finset L) (B : symmetricMatrices (Fin r)) :
    centralMovingLineDirection hs hpos η hη hlen hform E
      (J.splitProjection ((N).symm (symplecticLower B))) = -∑ q ∈ E, B.val (axis q) (axis q) := by
  unfold centralMovingLineDirection
  rw [LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [centralSignSplitProjection_apply_geometry, centralRealSplitCoordinates_line_diagonal,
    original_matrix_of_native_lower]
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
  ring

/-- In native coordinates the moving central character on the positive
noncompact summand is the corresponding diagonal sum multiplied by
`-1/4`. -/
theorem centralMovingLineDirection_native_upper
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (E : Finset L) (B : symmetricMatrices (Fin r)) :
    centralMovingLineDirection hs hpos η hη hlen hform E
      (J.splitProjection ((N).symm (symplecticUpper B))) =
        (-1 / 4 : ℂ) * ∑ q ∈ E, B.val (axis q) (axis q) := by
  unfold centralMovingLineDirection
  rw [LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [centralSignSplitProjection_apply_geometry, centralRealSplitCoordinates_line_diagonal,
    original_matrix_of_native_upper]
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
  ring

end CentralNativeEvaluation

section MinimalParabolicEvaluation

variable {r : ℕ}
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "N" => (originalNativeSymplecticMatrixCoordinates r).lie

/-- The original minimal real parabolic and the original compact
Lie algebra span the ambient Lie algebra. -/
theorem zeroSplitParabolic_tangent_sum :
    (zeroSplitParabolic r).toSubmodule ⊔ (originalSymplecticCartanPair r).k.toSubmodule = ⊤ := by
  let h₀ := symplecticDiagonalCartan (ι := Fin r)
  let _ : h₀.IsCartanSubalgebra := isCartanSubalgebra_symplecticDiagonalCartan
  let h := complexifiedLieSubalgebra h₀
  let _ : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra h₀
  let A := zeroRealSplitCartan r (fun i ↦ (r : ℝ) - i.val)
  have hA : A.val = Matrix.diagonal (zeroSplitDiagonal r) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [A, zeroRealSplitCartan, zeroSplitDiagonal, hij]
  have hmem : A ∈ h₀ := by
    change A.val.IsDiag
    rw [hA]
    exact Matrix.isDiag_diagonal _
  let H : h := ⟨(1 : ℂ) ⊗ₜ[ℝ] A, Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) hmem⟩
  have hH : (symplecticComplexification H.val).val =
      Matrix.diagonal (fun i ↦ (zeroSplitDiagonal r i : ℂ)) := by
    change (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] A)).val = _
    rw [symplecticComplexification_tmul, one_smul]
    change A.val.map (algebraMap ℝ ℂ) = _
    rw [hA]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  apply original_tangent_sum_of_grading h H
  · apply (symplecticComplexification (I := Fin r)).injective
    apply Subtype.ext
    change (symplecticComplexification (complexificationLieEquiv (originalSymplecticCartanPair r).theta H.val)).val =
      (symplecticComplexification (-H.val)).val
    rw [symplecticComplexification_theta (originalSymplecticCartanPair r).theta (fun _ ↦ rfl),
      map_neg]
    change -(symplecticComplexification H.val).val.transpose = -(symplecticComplexification H.val).val
    rw [hH, Matrix.diagonal_transpose]
  · intro z hz Y hY
    have hY' : ⁅H.val, Y⁆ = z • Y := Module.End.mem_eigenspace_iff.mp hY
    have he := congrArg (fun X : g ↦ (symplecticComplexification X).val) hY'
    rw [LieEquiv.map_lie, map_smul] at he
    change (symplecticComplexification H.val).val * (symplecticComplexification Y).val -
      (symplecticComplexification Y).val * (symplecticComplexification H.val).val =
        z • (symplecticComplexification Y).val at he
    rw [hH] at he
    apply (zeroSplitParabolic_mem r Y).mpr
    intro i j hij
    have hc := congrArg (fun A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦ A i j) he
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul] at hc
    have hmul : ((zeroSplitDiagonal r i : ℂ) - (zeroSplitDiagonal r j : ℂ) - z) *
        (symplecticComplexification Y).val i j = 0 := by linear_combination hc
    have hn : ((zeroSplitDiagonal r i : ℂ) - (zeroSplitDiagonal r j : ℂ) - z) ≠ 0 := by
      intro hz'
      have hz'' := congrArg Complex.re hz'
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hz''
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn

/-- The minimal real parabolic and the compact Lie algebra have zero
intersection. The compact inducing group is finite in this case. -/
theorem zeroSplitParabolic_tangent_disjoint :
    Disjoint (zeroSplitParabolic r).toSubmodule (originalSymplecticCartanPair r).k.toSubmodule := by
  apply Submodule.disjoint_def.mpr
  intro X hP hK
  have hskew := originalCompact_matrix_skew (r := r) ⟨X, hK⟩
  have htri := (zeroSplitParabolic_mem r X).mp hP
  apply (symplecticComplexification (I := Fin r)).injective
  rw [map_zero]
  apply Subtype.ext
  ext i j
  change (symplecticComplexification X).val i j = 0
  have h := congrArg (fun A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦ A i j) hskew
  simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
  rcases lt_trichotomy (zeroSplitDiagonal r i) (zeroSplitDiagonal r j) with hij | hij | hij
  · exact htri i j hij
  · obtain rfl := zeroSplitDiagonal_injective r hij
    linear_combination -h / 2
  · rw [← h, htri j i hij, neg_zero]

/-- Extend the moving infinitesimal character of the minimal real
parabolic by the same sum of original split diagonal entries. -/
def zeroMovingLineEvaluation (E : Finset (Fin r)) : Module.Dual ℂ g where
  toFun X := ∑ i ∈ E, (symplecticComplexification X).val (.inl i) (.inl i)
  map_add' X Y := by
    rw [map_add]
    exact Finset.sum_add_distrib
  map_smul' c X := by
    rw [map_smul]
    change (∑ i ∈ E, c • (symplecticComplexification X).val (.inl i) (.inl i)) =
      c • ∑ i ∈ E, (symplecticComplexification X).val (.inl i) (.inl i)
    rw [Finset.smul_sum]

theorem zeroMovingLineEvaluation_conjugation (E : Finset (Fin r)) (X : g) :
    zeroMovingLineEvaluation E (realLieConjugation _ X) =
      (starRingEnd ℂ) (zeroMovingLineEvaluation E X) := by
  change (∑ i ∈ E, (symplecticComplexification (complexificationConjugation _ X)).val
    (.inl i) (.inl i)) = (starRingEnd ℂ) (∑ i ∈ E, (symplecticComplexification X).val (.inl i) (.inl i))
  rw [symplecticComplexification_conjugation, map_sum]
  rfl

theorem zeroMovingLineEvaluation_compact_zero
    (E : Finset (Fin r)) (X : (originalSymplecticCartanPair r).k) :
    zeroMovingLineEvaluation E X.val = 0 := by
  change (∑ i ∈ E, (symplecticComplexification X.val).val (.inl i) (.inl i)) = 0
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg (fun A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦
    A (.inl i) (.inl i)) (originalCompact_matrix_skew X)
  simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
  linear_combination -h / 2

/-- For the minimal real parabolic the corresponding real functional is
the sum of the original split diagonal entries. -/
theorem zeroMovingLineEvaluation_real (E : Finset (Fin r))
    (X : LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    zeroMovingLineEvaluation E ((1 : ℂ) ⊗ₜ[ℝ] X) =
      ((∑ i ∈ E, X.val (.inl i) (.inl i) : ℝ) : ℂ) := by
  unfold zeroMovingLineEvaluation
  change (∑ i ∈ E, (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] X)).val (.inl i) (.inl i)) = _
  rw [symplecticComplexification_tmul, one_smul, Complex.ofReal_sum] <;> rfl

theorem zeroMovingLineEvaluation_differential
    (ν : Module.Dual ℂ (Fin r → ℂ)) (E : Finset (Fin r)) (v : ℂ)
    (X : zeroSplitParabolic r) :
    (zeroSplitParameterCharacter r (ν + v • zeroMovingLineDirection E)).differential X =
      (zeroSplitParameterCharacter r ν).differential X + v * zeroMovingLineEvaluation E X.val := by
  change (ν + v • zeroMovingLineDirection E) (zeroSplitProjection r X) = _
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zeroMovingLineDirection,
    LinearMap.sum_apply]
  rfl

theorem zeroMovingLineEvaluation_native_lower
    (E : Finset (Fin r)) (B : symmetricMatrices (Fin r)) :
    zeroMovingLineEvaluation E ((N).symm (symplecticLower B)) =
      -Complex.I * ∑ i ∈ E, B.val i i := by
  unfold zeroMovingLineEvaluation
  change (∑ i ∈ E, (symplecticComplexification ((N).symm (symplecticLower B))).val
    (.inl i) (.inl i)) = _
  simp only [original_matrix_of_native_lower, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]

theorem zeroMovingLineEvaluation_native_upper
    (E : Finset (Fin r)) (B : symmetricMatrices (Fin r)) :
    zeroMovingLineEvaluation E ((N).symm (symplecticUpper B)) =
      (Complex.I / 4) * ∑ i ∈ E, B.val i i := by
  unfold zeroMovingLineEvaluation
  change (∑ i ∈ E, (symplecticComplexification ((N).symm (symplecticUpper B))).val
    (.inl i) (.inl i)) = _
  simp only [original_matrix_of_native_upper, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]

end MinimalParabolicEvaluation

end ClassicalFPP.SectionFour
