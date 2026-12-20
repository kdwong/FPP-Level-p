import ClassicalFPP.SectionFourProposition45
import ClassicalFPP.SectionFourSignNestedCoordinate
import ClassicalFPP.SectionFourLemma47DiagonalConjugation

/-! Actual compact root weights of the detecting type in Proposition 4.5. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups Matrix Module
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n a b : ℕ}

local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V₀" => Fin n → ℂ
local notation "B₀" => Pi.basisFun ℂ (Fin n)
local notation "Idx" => Set.powersetCard (Fin n) a × Set.powersetCard (Fin n) b
local notation "E" => (⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^b V₀)
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

/-- The point of the complex compact group acting in the defining
representation by multiplication by `z` on coordinate `i`. -/
def nativeAxisPoint (i : Fin n) (z : ℂˣ) : Points :=
  WithConv.toConv (nativePointOfMatrix (Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal (fun j ↦ if j = i then (z : ℂ) else 1)) (by
      rw [Matrix.det_diagonal, Finset.prod_ite_eq']
      simpa only [Finset.mem_univ, if_true] using z.ne_zero)))

/-- The point on the diagonal torus of the actual two-coordinate compact
root subgroup, in coordinates diagonalizing its circle. -/
def nativeExchangePoint (i j : Fin n) (z : ℂˣ) : Points :=
  nativeAxisPoint i z * nativeAxisPoint j z⁻¹

private theorem nativeAxisPoint_defining (i : Fin n) (z : ℂˣ) :
    atPoint (nativeAxisPoint i z).ofConv (centralNativeCompactDefining n) =
      (Matrix.diagonal (fun j ↦ if j = i then (z : ℂ) else 1)).toLin' :=
  nativeDefining_atPointOfMatrix _

theorem nativeAxisPoint_matrix (i : Fin n) (z : ℂˣ) :
    ((originalNativeSymplecticMatrixCoordinates n).points (nativeAxisPoint i z)).val =
      1 + Matrix.single i i ((z : ℂ) - 1) := by
  let u : Matrix.GeneralLinearGroup (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal (fun j ↦ if j = i then (z : ℂ) else 1)) (by
      rw [Matrix.det_diagonal, Finset.prod_ite_eq']
      simpa only [Finset.mem_univ, if_true] using z.ne_zero)
  change ((originalNativeSymplecticMatrixCoordinates n).points (lemma47NativePointOfMatrix n u)).val = _
  rw [lemma47NativePointOfMatrix_apply]
  ext j k
  by_cases h : j = k
  · subst k
    by_cases hj : j = i
    · subst j
      simp [u, Matrix.single_apply]
    · simp [u, Matrix.single_apply, hj, Ne.symm hj]
  · simp [u, Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply_ne _ h, h]
    exact fun hj hk ↦ (h (hj.symm.trans hk)).elim

theorem nativeExchangePoint_matrix {i j : Fin n} (hij : i ≠ j) (z : ℂˣ) :
    ((originalNativeSymplecticMatrixCoordinates n).points (nativeExchangePoint i j z)).val =
      1 + Matrix.single i i ((z : ℂ) - 1) + Matrix.single j j ((↑z⁻¹ : ℂ) - 1) := by
  rw [nativeExchangePoint, map_mul]
  change _ * _ = _
  rw [nativeAxisPoint_matrix, nativeAxisPoint_matrix]
  simp [Matrix.add_mul, Matrix.mul_add, hij]

/-- The exponent of one coordinate on an exterior tensor monomial,
including the inverse determinant twist. -/
def signExteriorAxisWeight (S T : Finset (Fin n)) (i : Fin n) : ℤ :=
  (if i ∈ S then 1 else 0) + (if i ∈ T then 1 else 0) - 1

private theorem nativeAxisPoint_exteriorTensor (i : Fin n) (z : ℂˣ) (p : Idx) :
    let B := (Module.Basis.exteriorPower a (B₀)).tensorProduct (Module.Basis.exteriorPower b (B₀))
    atPoint (nativeAxisPoint i z).ofConv (centralNativeExteriorTensorDetInverse n a b) (B p) =
      ((z : ℂ) ^ signExteriorAxisWeight p.1.val p.2.val i) • B p := by
  classical
  intro B
  let q := (nativeAxisPoint i z).ofConv
  let d (j : Fin n) : ℂ := if j = i then (z : ℂ) else 1
  have hd (j : Fin n) : atPoint q (centralNativeCompactDefining n) ((B₀) j) = d j • (B₀) j := by
    rw [nativeAxisPoint_defining, Pi.basisFun_apply]
    change (Matrix.diagonal d).mulVec (Pi.single j 1) = _
    exact (Matrix.diagonal_mulVec_single d j 1).trans (Pi.single_smul' j (d j) 1)
  have hdet : (atPoint q (centralNativeCompactDefining n)).det = (z : ℂ) := by
    rw [nativeAxisPoint_defining, LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_ite_eq'] <;> simp
  let χ := q ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A)
  have hχ : χ * (z : ℂ) = 1 := by
    simpa only [χ, hdet] using centralNativeDetInverse_mul_det q
  have hχ' : χ = (z : ℂ)⁻¹ := by
    calc
      _ = (χ * (z : ℂ)) * (z : ℂ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ z.ne_zero, mul_one]
      _ = _ := by rw [hχ, one_mul]
  have hprod (S : Finset (Fin n)) : (∏ j ∈ S, d j) = if i ∈ S then (z : ℂ) else 1 := by
    dsimp only [d]
    rw [Finset.prod_ite_eq']
  rw [exteriorTensorDetInverse_atPoint_basis_smul (B₀) q d hd p]
  change (χ * (∏ j ∈ p.1.val, d j) * (∏ j ∈ p.2.val, d j)) • B p = _
  rw [hχ', hprod, hprod]
  by_cases h₁ : i ∈ p.1.val <;> by_cases h₂ : i ∈ p.2.val <;>
    norm_num [signExteriorAxisWeight, h₁, h₂, z.ne_zero]

private theorem nativeExchangePoint_exteriorTensor (i j : Fin n) (z : ℂˣ) (p : Idx) :
    let B := (Module.Basis.exteriorPower a (B₀)).tensorProduct (Module.Basis.exteriorPower b (B₀))
    atPoint (nativeExchangePoint i j z).ofConv (centralNativeExteriorTensorDetInverse n a b) (B p) =
      ((z : ℂ) ^ (signExteriorAxisWeight p.1.val p.2.val i -
        signExteriorAxisWeight p.1.val p.2.val j)) • B p := by
  intro B
  rw [nativeExchangePoint, atPoint_convMul, nativeAxisPoint_exteriorTensor, map_smul,
    nativeAxisPoint_exteriorTensor, smul_smul]
  rw [Units.val_inv_eq_inv_val, mul_comm, _root_.inv_zpow, zpow_sub₀ z.ne_zero, div_eq_mul_inv]

private theorem weight_of_diagonal_basis_eigenvector
    {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis I ℂ V) (L : V →ₗ[ℂ] V) (d : I → ℤ)
    (hdiag : ∀ q, L (B q) = ((2 : ℂ) ^ d q) • B q)
    (w : V) (hw : w ≠ 0) (k : ℤ) (hk : L w = ((2 : ℂ) ^ k) • w) :
    ∃ q, k = d q := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, B.repr w q ≠ 0 := by
    by_contra! h
    apply hw
    apply B.repr.injective
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using h i
  have hcoord : ∀ v, B.repr (L v) q =
      ((2 : ℂ) ^ d q) * B.repr v q := by
    let coefficient := B.coord q
    have he : coefficient.comp L = ((2 : ℂ) ^ d q) • coefficient := by
      apply B.ext
      intro i
      change coefficient (L (B i)) = ((2 : ℂ) ^ d q) • coefficient (B i)
      rw [hdiag, map_smul]
      by_cases h : i = q
      · rw [h]
      · simp [coefficient, Basis.coord_apply, Basis.repr_self, h, Ne.symm h]
    exact fun v ↦ LinearMap.congr_fun he v
  have hh := congrArg (fun v : V ↦ B.repr v q) hk
  rw [hcoord, map_smul, Finsupp.smul_apply, smul_eq_mul] at hh
  have hs := mul_right_cancel₀ hq hh.symm
  have hreal : (2 : ℝ) ^ k = (2 : ℝ) ^ d q := by
    simpa only [norm_zpow, Complex.norm_ofNat] using congrArg norm hs
  exact ⟨q, zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) hreal⟩

private theorem bounds_of_point_eigenvector
    {R T V : Type*} [CommRing R] [Bialgebra ℂ R]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
    [c : TauCeti.Comodule ℂ R T] [e : TauCeti.Comodule ℂ R V]
    (F : Hom ℂ R T V) (hF : Function.Injective F) (p : R →ₐ[ℂ] ℂ)
    (lo hi : ℤ) (hbound : ∀ (x : V) (_ : x ≠ 0) (k : ℤ),
      atPoint p e x = ((2 : ℂ) ^ k) • x → lo ≤ k ∧ k ≤ hi)
    (w : T) (hw : w ≠ 0) (k : ℤ) (hk : atPoint p c w = ((2 : ℂ) ^ k) • w) :
    lo ≤ k ∧ k ≤ hi := by
  apply hbound (F w) (fun h ↦ hw (hF (h.trans (map_zero F).symm)))
  change atPoint p e (F.toLinearMap w) = ((2 : ℂ) ^ k) • F.toLinearMap w
  rw [atPoint_natural p F.toLinearMap F.map_coact w, hk, map_smul]

private theorem signExteriorAxisWeight_bounds (S T : Finset (Fin n)) (i : Fin n) :
    -1 ≤ signExteriorAxisWeight S T i ∧ signExteriorAxisWeight S T i ≤ 1 := by
  unfold signExteriorAxisWeight
  split_ifs <;> omega

private theorem signExteriorExchangeWeight_bounds (S T : Finset (Fin n)) (i i' : Fin n) :
    -2 ≤ signExteriorAxisWeight S T i - signExteriorAxisWeight S T i' ∧
      signExteriorAxisWeight S T i - signExteriorAxisWeight S T i' ≤ 2 := by
  obtain ⟨hli, hri⟩ := signExteriorAxisWeight_bounds S T i
  obtain ⟨hli', hri'⟩ := signExteriorAxisWeight_bounds S T i'
  omega

/-- A compact type realized in two exterior columns with an inverse
determinant twist. The same realization controls the circle degrees of
the lowest and the detecting types. -/
def ExteriorTensorDetInverseEmbedding (τ : CompactType A₀) : Prop :=
  ∃ a b : ℕ,
    letI := τ.action
    letI := centralNativeExteriorTensorDetInverse n a b
    ∃ F : Hom ℂ A (Fin τ.dim → ℂ) ((⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^b V₀)), Function.Injective F

private theorem nativeAxisPoint_exteriorBounds (i : Fin n) (v : E) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (V := E) (nativeAxisPoint i (Units.mk0 (2 : ℂ) (by norm_num))).ofConv
      (centralNativeExteriorTensorDetInverse n a b) v = ((2 : ℂ) ^ k) • v) :
    -1 ≤ k ∧ k ≤ 1 := by
  let B := (Module.Basis.exteriorPower a (B₀)).tensorProduct (Module.Basis.exteriorPower b (B₀))
  let L := atPoint (V := E) (nativeAxisPoint i (Units.mk0 (2 : ℂ) (by norm_num))).ofConv
    (centralNativeExteriorTensorDetInverse n a b)
  let d (q : Idx) := signExteriorAxisWeight q.1.val q.2.val i
  have hdiag (q : Idx) : L (B q) = ((2 : ℂ) ^ d q) • B q :=
    nativeAxisPoint_exteriorTensor (a := a) (b := b) i _ q
  obtain ⟨q, rfl⟩ := weight_of_diagonal_basis_eigenvector B L d hdiag v hv k hk
  exact signExteriorAxisWeight_bounds q.1.val q.2.val i

private theorem nativeExchangePoint_exteriorBounds (i i' : Fin n) (v : E) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (V := E) (nativeExchangePoint i i' (Units.mk0 (2 : ℂ) (by norm_num))).ofConv
      (centralNativeExteriorTensorDetInverse n a b) v = ((2 : ℂ) ^ k) • v) :
    -2 ≤ k ∧ k ≤ 2 := by
  let B := (Module.Basis.exteriorPower a (B₀)).tensorProduct (Module.Basis.exteriorPower b (B₀))
  let L := atPoint (V := E) (nativeExchangePoint i i' (Units.mk0 (2 : ℂ) (by norm_num))).ofConv
    (centralNativeExteriorTensorDetInverse n a b)
  let d (q : Idx) := signExteriorAxisWeight q.1.val q.2.val i -
    signExteriorAxisWeight q.1.val q.2.val i'
  have hdiag (q : Idx) : L (B q) = ((2 : ℂ) ^ d q) • B q :=
    nativeExchangePoint_exteriorTensor (a := a) (b := b) i i' _ q
  obtain ⟨q, rfl⟩ := weight_of_diagonal_basis_eigenvector B L d hdiag v hv k hk
  exact signExteriorExchangeWeight_bounds q.1.val q.2.val i i'

/-- One coordinate contributes degree between minus one and one. -/
theorem ExteriorTensorDetInverseEmbedding.endWeight (τ : CompactType A₀)
    (hτ : ExteriorTensorDetInverseEmbedding τ) (i : Fin n)
    (v : Fin τ.dim → ℂ) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (nativeAxisPoint i (Units.mk0 (2 : ℂ) (by norm_num))).ofConv τ.action v =
      ((2 : ℂ) ^ k) • v) : -1 ≤ k ∧ k ≤ 1 := by
  obtain ⟨a, b, F, hF⟩ := hτ
  let U := (⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^b V₀)
  exact bounds_of_point_eigenvector (R := A) (T := Fin τ.dim → ℂ) (V := U) (c := τ.action)
    (e := centralNativeExteriorTensorDetInverse n a b) F hF
    (nativeAxisPoint i (Units.mk0 (2 : ℂ) (by norm_num))).ofConv
    (-1) 1 (nativeAxisPoint_exteriorBounds (a := a) (b := b) i) v hv k hk

/-- The difference of two coordinate degrees has absolute value at most two. -/
theorem ExteriorTensorDetInverseEmbedding.exchangeWeight (τ : CompactType A₀)
    (hτ : ExteriorTensorDetInverseEmbedding τ) (i i' : Fin n)
    (v : Fin τ.dim → ℂ) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (nativeExchangePoint i i' (Units.mk0 (2 : ℂ) (by norm_num))).ofConv τ.action v =
      ((2 : ℂ) ^ k) • v) : -2 ≤ k ∧ k ≤ 2 := by
  obtain ⟨a, b, F, hF⟩ := hτ
  let U := (⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^b V₀)
  exact bounds_of_point_eigenvector (R := A) (T := Fin τ.dim → ℂ) (V := U) (c := τ.action)
    (e := centralNativeExteriorTensorDetInverse n a b) F hF
    (nativeExchangePoint i i' (Units.mk0 (2 : ℂ) (by norm_num))).ofConv
    (-2) 2 (nativeExchangePoint_exteriorBounds (a := a) (b := b) i i') v hv k hk

section Detecting

variable {m s j b : ℕ}

local notation "C" => compactSymplecticCoordinateAlgebra (m + 1)
local notation "W" => originalNativeCompactWeightData (m + 1)

/-- The detecting type embeds in the two specified exterior powers. -/
theorem signDetectingType_exteriorTensorEmbedding (τ : CompactType C)
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (m + 1) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (hm : m + 1 = 2 * s + j + b) :
    ExteriorTensorDetInverseEmbedding τ := by
  obtain ⟨F, hF, _⟩ := signDetectingType_complementaryColumns τ hτ hj hm
  exact ⟨_, _, F, hF⟩

/-- The detecting type has only the three end degrees of Proposition 4.5. -/
theorem signDetectingType_endWeight (τ : CompactType C)
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (m + 1) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (hm : m + 1 = 2 * s + j + b) (i : Fin (m + 1))
    (v : Fin τ.dim → ℂ) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (nativeAxisPoint i (Units.mk0 (2 : ℂ) (by norm_num))).ofConv τ.action v =
      ((2 : ℂ) ^ k) • v) : -1 ≤ k ∧ k ≤ 1 :=
  ExteriorTensorDetInverseEmbedding.endWeight τ
    (signDetectingType_exteriorTensorEmbedding τ hτ hj hm) i v hv k hk

/-- The detecting type has exchange degree of absolute value at most two. -/
theorem signDetectingType_exchangeWeight (τ : CompactType C)
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (m + 1) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (hm : m + 1 = 2 * s + j + b) (i i' : Fin (m + 1))
    (v : Fin τ.dim → ℂ) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (nativeExchangePoint i i' (Units.mk0 (2 : ℂ) (by norm_num))).ofConv τ.action v =
      ((2 : ℂ) ^ k) • v) : -2 ≤ k ∧ k ≤ 2 :=
  ExteriorTensorDetInverseEmbedding.exchangeWeight τ
    (signDetectingType_exteriorTensorEmbedding τ hτ hj hm) i i' v hv k hk

theorem nativeRootWeight_of_conjugate {T : Type*} [AddCommGroup T] [Module ℂ T]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] C) T)
    (p q : WithConv ((ℂ ⊗[ℝ] C) →ₐ[ℂ] ℂ)) (v : T) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (p * q * p⁻¹).ofConv c v = ((2 : ℂ) ^ k) • v) :
    ∃ w : T, w ≠ 0 ∧ atPoint q.ofConv c w = ((2 : ℂ) ^ k) • w := by
  let w := atPoint p⁻¹.ofConv c v
  refine ⟨w, ?_, ?_⟩
  · intro h
    apply hv
    have hh := congrArg (atPoint p.ofConv c) h
    change atPoint p.ofConv c (atPoint p⁻¹.ofConv c v) = atPoint p.ofConv c 0 at hh
    simpa only [← atPoint_convMul c p p⁻¹, mul_inv_cancel, atPoint_convOne, map_zero] using hh
  · have h := congrArg (atPoint p⁻¹.ofConv c) hk
    rw [← atPoint_convMul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, map_smul] at h
    exact (atPoint_convMul c q p⁻¹ v).symm.trans (by simpa only [w] using h)

/-- A compact circle on any conjugate pair of axes has the same bound.
The parity of the inducing coefficient then leaves only the degrees of
the normalized rank-one calculation. -/
theorem signDetectingType_conjugateExchangeDegrees (τ : CompactType C)
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (m + 1) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (hm : m + 1 = 2 * s + j + b) (i i' : Fin (m + 1))
    (p : WithConv ((ℂ ⊗[ℝ] C) →ₐ[ℂ] ℂ)) (v : Fin τ.dim → ℂ) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (p * nativeExchangePoint i i' (Units.mk0 (2 : ℂ) (by norm_num)) * p⁻¹).ofConv
      τ.action v = ((2 : ℂ) ^ k) • v) :
    (k % 2 = 0 → k = -2 ∨ k = 0 ∨ k = 2) ∧ (k % 2 = 1 → k = -1 ∨ k = 1) := by
  obtain ⟨w, hw, he⟩ := nativeRootWeight_of_conjugate τ.action p _ v hv k hk
  obtain ⟨hl, hr⟩ := signDetectingType_exchangeWeight τ hτ hj hm i i' w hw k he
  exact sign_exchange_circle_degrees (abs_le.mpr ⟨by simpa using hl, hr⟩)

/-- At an end the even branch contributes just degree zero, and the odd
branch only the two degrees of absolute value one. -/
theorem signDetectingType_conjugateEndDegrees (τ : CompactType C)
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (m + 1) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (hm : m + 1 = 2 * s + j + b) (i : Fin (m + 1))
    (p : WithConv ((ℂ ⊗[ℝ] C) →ₐ[ℂ] ℂ)) (v : Fin τ.dim → ℂ) (hv : v ≠ 0) (k : ℤ)
    (hk : atPoint (p * nativeAxisPoint i (Units.mk0 (2 : ℂ) (by norm_num)) * p⁻¹).ofConv
      τ.action v = ((2 : ℂ) ^ k) • v) :
    (k % 2 = 0 → k = 0) ∧ (k % 2 = 1 → k = -1 ∨ k = 1) := by
  obtain ⟨w, hw, he⟩ := nativeRootWeight_of_conjugate τ.action p _ v hv k hk
  obtain ⟨hl, hr⟩ := signDetectingType_endWeight τ hτ hj hm i w hw k he
  constructor <;> omega

end Detecting

section CircleRestriction

variable {C V : Type*} [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]

local notation "L₁" => DiagonalLaurentCoordinate (Fin 1)

set_option maxHeartbeats 900000 in
/-- The integral differential weight spaces for an algebraic circle
exhaust the representation. A bound tested at the point `2` therefore
bounds the entire differential, and the weight determines the action
at every point of the same circle. -/
theorem algebraicCircle_boundedWeights
    (f : C →ₐc[ℂ] L₁) (d : TauCeti.Comodule ℂ C V) (lo hi : ℤ)
    (hbound : ∀ (k : ℤ) (v : V), v ≠ 0 →
      atPoint ((diagonalLaurentEvaluation 1 (fun _ ↦ Units.mk0 2 (by norm_num))).comp f.toAlgHom)
        d v = ((2 : ℂ) ^ k) • v → lo ≤ k ∧ k ≤ hi) :
    let D := coordinateTangentMap f (diagonalLaurentTangent (0 : Fin 1))
    let circleAction := letI := d; coactComponent (tangentFunctional C D) (M := V)
    (⨆ k : ℤ, ⨆ _ : lo ≤ k ∧ k ≤ hi, Module.End.eigenspace circleAction (k : ℂ)) = ⊤ ∧
      ∀ (k : ℤ) (v : V), v ∈ Module.End.eigenspace circleAction (k : ℂ) → ∀ z : ℂˣ,
        atPoint ((diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp f.toAlgHom) d v =
          ((z : ℂ) ^ k) • v := by
  intro D circleAction
  let e : TauCeti.Comodule ℂ L₁ V := corestrictRationalComodule f.toCoalgHom d
  have hE (v : V) : circleAction v = LinearMap.tensorComponent (diagonalLaurentExponent (0 : Fin 1)) (e.coact v) := by
    change LinearMap.tensorComponent (tangentFunctional C D) (d.coact v) =
      LinearMap.tensorComponent (diagonalLaurentExponent (0 : Fin 1))
        (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (d.coact v))
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    have hD : tangentFunctional C D =
        (diagonalLaurentExponent (0 : Fin 1)).comp f.toCoalgHom.toLinearMap :=
      (coordinateTangentMap_functional f (diagonalLaurentTangent (0 : Fin 1))).trans
        (congrArg (fun ell : L₁ →ₗ[ℂ] ℂ ↦ ell.comp f.toCoalgHom.toLinearMap)
          (diagonalLaurentTangent_functional (0 : Fin 1)))
    exact congrArg (fun functional : C →ₗ[ℂ] ℂ ↦ LinearMap.tensorComponent functional (d.coact v)) hD
  have heval (β : Fin 1 → ℤ) (v : V)
      (hv : e.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β) (z : ℂˣ) :
      atPoint ((diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp f.toAlgHom) d v =
        ((z : ℂ) ^ β 0) • v := by
    calc
      _ = atPoint (diagonalLaurentEvaluation 1 (fun _ ↦ z)) e v := by
        let evaluation := (diagonalLaurentEvaluation 1 (fun _ ↦ z)).toLinearMap
        change LinearMap.tensorComponent (evaluation.comp f.toCoalgHom.toLinearMap) (d.coact v) =
          LinearMap.tensorComponent evaluation
            (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (d.coact v))
        rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
      _ = _ := by
        change LinearMap.tensorComponent (diagonalLaurentEvaluation 1 (fun _ ↦ z)).toLinearMap
          (e.coact v) = _
        rw [hv, LinearMap.tensorComponent_tmul]
        change diagonalLaurentEvaluation 1 (fun _ ↦ z) (diagonalLaurentMonomial β) • v = _
        rw [diagonalLaurentEvaluation_monomial, Fin.prod_univ_one, Units.val_zpow_eq_zpow_val]
  constructor
  · let S := ⨆ k : ℤ, ⨆ _ : lo ≤ k ∧ k ≤ hi, Module.End.eigenspace circleAction (k : ℂ)
    change S = ⊤
    by_contra hS
    have hq : S.mkQ ≠ 0 := by
      intro h
      apply hS
      rw [← Submodule.ker_mkQ S, h, LinearMap.ker_zero]
    obtain ⟨β, v, hv, hβ⟩ := diagonalLaurent_detects_weight (I := Fin 1) e S.mkQ hq
    have hv₀ : v ≠ 0 := fun h ↦ hv (by rw [h, map_zero])
    have hb := hbound (β 0) v hv₀ (heval β v hβ (Units.mk0 2 (by norm_num)))
    have hm : v ∈ Module.End.eigenspace circleAction (β 0 : ℂ) := by
      apply Module.End.mem_eigenspace_iff.mpr
      rw [hE, hβ, LinearMap.tensorComponent_tmul, diagonalLaurentExponent_monomial]
    exact hv (Submodule.Quotient.mk_eq_zero S |>.mpr
      (Submodule.mem_iSup_of_mem (β 0) (Submodule.mem_iSup_of_mem hb hm)))
  · intro k v hv z
    apply heval (fun _ ↦ k) v _ z
    apply diagonalLaurent_coact_of_eigen
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [← hE]
    exact Module.End.mem_eigenspace_iff.mp hv

end CircleRestriction

end ClassicalFPP.SectionFour
