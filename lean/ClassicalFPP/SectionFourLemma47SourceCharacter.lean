import ClassicalFPP.SectionFourLemma47RotationPoint
import ClassicalFPP.SectionFourLemma47SourceFunctional
import ClassicalFPP.PointRepresentation

/-! The distinguished vector and functional in the ambient compact type. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

attribute [local instance] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "W" => Sigma I₀
local notation "D" => Lemma47CompactRotationProduct R j b m
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "C" => ℂ ⊗[ℝ] A₀
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action
local notation "N" => (originalNativeSymplecticMatrixCoordinates (n + 1)).points
local notation "χ" => (lemma47LowestCompactCharacter (m := m) (j := j) (b := b))

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (l : ℕ) : FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin l) ℝ).incl.toLinearMap Subtype.val_injective
private local instance (δ : CompactType A₀) : LieRingModule (Matrix I I ℂ) (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ (Matrix I I ℂ) (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "g" => (lemma47CompactIsotropicFrame (n := n + 1) (m := m) (R := R) (j := j) (b := b) e)
local notation "a" => lemma47NativePointOfMatrix (n + 1) (g)
local notation "eRow" => ((lemma47ProductAxes (R := R) (j := j) (b := b) (m := m)).trans e)
local notation "p" => (lemma47SplitRotationPoint (n := n + 1) (m := m) (R := R) (j := j) (b := b) e d hd he)

/-- The actual compact restriction in isotropic coordinates. -/
def lemma47FramedCompactPoint : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (C →ₐ[ℂ] ℂ) :=
  (MulAut.conj (a)⁻¹).toMonoidHom.comp (BialgHom.mapDomain (r))

local notation "P" => (lemma47FramedCompactPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d)

theorem lemma47FramedCompactPoint_apply (x : WithConv (B →ₐ[ℂ] ℂ)) :
    P x = (a)⁻¹ * toConv (x.ofConv.comp (r).toAlgHom) * (a) := by
  let u : WithConv (C →ₐ[ℂ] ℂ) := a
  let q : WithConv (C →ₐ[ℂ] ℂ) := toConv (x.ofConv.comp (r).toAlgHom)
  exact congrArg (fun s : WithConv (C →ₐ[ℂ] ℂ) ↦ u⁻¹ * q * s) (inv_inv u)

/-- Translation by the isotropic frame intertwines the framed compact
action with the original ambient compact action. -/
theorem lemma47FramedCompact_eval (δ : CompactType A₀) (q : WithConv (B →ₐ[ℂ] ℂ)) (v : V δ) :
    atPoint (q.ofConv.comp (r).toAlgHom) δ.action (atPoint (a).ofConv δ.action v) =
      atPoint (a).ofConv δ.action (atPoint (P q).ofConv δ.action v) := by
  let t := toConv (q.ofConv.comp (r).toAlgHom)
  let u : WithConv (C →ₐ[ℂ] ℂ) := a
  change atPoint t.ofConv δ.action (atPoint u.ofConv δ.action v) = _
  rw [← atPoint_convMul, ← atPoint_convMul, lemma47FramedCompactPoint_apply]
  have h : u * (u⁻¹ * t * u) = t * u := by
    have hu : u * u⁻¹ = 1 := mul_inv_cancel u
    have ht : (1 : WithConv (C →ₐ[ℂ] ℂ)) * t = t := one_mul t
    rw [← mul_assoc u (u⁻¹ * t) u, ← mul_assoc u u⁻¹ t, hu, ht]
  exact congrArg (fun s : WithConv (C →ₐ[ℂ] ℂ) ↦ atPoint s.ofConv δ.action v) h.symm

include e d hd he in
private theorem framed_rotation_diagonal (x : D) :
    let q := P (p (x.1, (x.2.1, 1)))
    (N q).val = Matrix.diagonal (fun i ↦
      (lemma47DiagonalProductValues (fun _ ↦ 1) (lemma47RotationParameter x) (lemma47RotationSign x) (e.symm i) : ℂ)) := by
  let q := p (x.1, (x.2.1, 1))
  have h := lemma47SplitDiagonalProductPoint_matrix e d hd he (fun _ ↦ 1) (lemma47RotationParameter x)
    (lemma47RotationSign x) (lemma47RotationSign_square x)
  change (N (P q)).val = _
  rw [lemma47FramedCompactPoint_apply, map_mul N, map_mul N, map_inv N (a), lemma47NativePointOfMatrix_apply]
  rw [show q.ofConv = _ from lemma47SplitRotationPoint_noResidual e d hd he x]
  exact h

include e d hd he in
private theorem framed_rotation_residual (q : WithConv ((ℂ ⊗[ℝ]
    compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)) :
    P (p (1, (1, q))) = toConv (q.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom) := by
  let t := toConv (q.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom)
  let H := ((originalNativeSymplecticMatrixCoordinates m).points q).val
  have ht : (N t).val.submatrix e e = Matrix.fromBlocks H 0 0 (1 : Matrix W W ℂ) :=
    lemma47NativeBlockCoordinate_atPoint e q
  have hb : (N t).val.submatrix e e =
      Matrix.fromBlocks H 0 0 (Matrix.blockDiagonal' (1 : ∀ i : J₀, Matrix (I₀ i) (I₀ i) ℂ)) := by
    rw [Matrix.blockDiagonal'_one]
    exact ht
  have hc := lemma47CompactIsotropicFrame_on_blockMatrix e (N t).val H _ hb
  have h1 : (fun i : J₀ ↦ lemma47CompactFrameBlockInverse i *
      (1 : ∀ i : J₀, Matrix (I₀ i) (I₀ i) ℂ) i * lemma47CompactFrameBlock i) = 1 := by
    funext i
    rcases i with i | i
    · change planeIsotropicChangeInverse * 1 * planeIsotropicChange = 1
      rw [Matrix.mul_one, planeIsotropicChange_inverse_mul]
    · simp [lemma47CompactFrameBlockInverse, lemma47CompactFrameBlock]
  rw [h1, Matrix.blockDiagonal'_one] at hc
  apply lemma47NativePoint_injective (n + 1)
  apply Units.ext
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  rw [lemma47FramedCompactPoint_apply, lemma47SplitRotationPoint_residual e d hd he q,
    map_mul N, map_mul N, map_inv N (a), lemma47NativePointOfMatrix_apply]
  exact hc.trans ht.symm

/-- The product weight of the source in the isotropic frame. -/
abbrev lemma47SourceWeight (A : ℤ) (k : Fin R → ℕ) : I → ℤ :=
  fun i ↦ (EnlargedCompactWeight.original A k).row ((eRow).symm i)

private theorem sourceWeight_product (A : ℤ) (k : Fin R → ℕ) :
    lemma47ProductWeight e (lemma47SourceWeight e A k) = EnlargedCompactWeight.original A k := by
  have h (x : EnlargedCompactWeight.Coordinates R j b m) :
      lemma47SourceWeight e A k ((eRow) x) = (EnlargedCompactWeight.original A k).row x :=
    congrArg (EnlargedCompactWeight.original A k).row ((eRow).symm_apply_apply x)
  unfold lemma47ProductWeight EnlargedCompactWeight.original
  congr 1 <;> funext i
  · exact h (.inl (.inl i))
  · exact h (.inl (.inr i))
  · exact h (.inr (.inl (.inl i)))
  · exact h (.inr (.inl (.inr i)))
  · exact h (.inr (.inr i))

private theorem sourceWeight_residual (A : ℤ) (k : Fin R → ℕ) (i : Fin m) :
    lemma47SourceWeight e A k (e (.inl i)) = A := by
  have h := congrArg (fun v : EnlargedCompactWeight R j b m ↦ v.holomorphic i) (sourceWeight_product e A k)
  exact h

private theorem residualBlock_support (A : ℤ) (k : Fin R → ℕ) (X : Matrix (Fin m) (Fin m) ℂ) :
    ∀ i j, Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ)) i j ≠ 0 →
      lemma47SourceWeight e A k i = A ∧ lemma47SourceWeight e A k j = A := by
  intro i j h
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j
  · exact ⟨sourceWeight_residual e A k i, sourceWeight_residual e A k j⟩
  all_goals
    simp [Matrix.reindex_apply, Matrix.submatrix_apply] at h

private theorem residualBlock_trace (X : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ))).trace = X.trace := by
  change (∑ i, Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ) (e.symm i) (e.symm i)) = _
  rw [← e.sum_comp (fun i ↦ Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ) (e.symm i) (e.symm i))]
  simp [Fintype.sum_sum_type, Matrix.trace, Matrix.diag]

private theorem sourceWeight_diagonal_character (A : ℕ) (hA : A ≠ 0) (k : Fin R → ℕ) (x : D) :
    (∏ i, (((lemma47DiagonalProductValues (fun _ ↦ 1) (lemma47RotationParameter x) (lemma47RotationSign x)
      (e.symm i)) ^ lemma47SourceWeight e (A : ℤ) k i : ℂˣ) : ℂ)) = (χ A k (x.1, (x.2.1, 1)) : ℂ) := by
  rw [lemma47DiagonalProduct_character e, sourceWeight_product e, lemma47LowestCompactCharacter_apply]
  have h1 : (originalNativeSymplecticMatrixCoordinates m).points 1 = 1 :=
    map_one ((originalNativeSymplecticMatrixCoordinates m).points)
  change _ = _ * (_ * (_ * (((originalNativeSymplecticMatrixCoordinates m).points 1).val.det ^ A)))
  rw [h1, Units.val_one, det_one, one_pow, mul_one]
  have hc : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hA)
  simp only [EnlargedCompactWeight.original, sub_sub_cancel, ← hc]
  change (∏ i : Fin m, (((1 : ℂˣ) ^ (A : ℤ)).val : ℂ)) * _ = _
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one, one_pow, Finset.prod_const_one, one_mul]

private theorem sourceWeight_residual_character (A : ℕ) (k : Fin R → ℕ)
    (q : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)) :
    (χ A k (1, (1, q)) : ℂ) = (((originalNativeSymplecticMatrixCoordinates m).points q).val.det ^ A) := by
  rw [lemma47LowestCompactCharacter_apply]
  have ht (i : Fin R) : lemma47RotationParameter ((1, (1, q)) : D) i = 1 := map_one _
  have hs (i : Fin j ⊕ Fin b) : (lemma47RotationSign ((1, (1, q)) : D) i : ℂ) = 1 := rfl
  simp only [ht, hs, Units.val_one, one_pow, Finset.prod_const_one, one_mul]

include e d hd he in
/-- In the original compact type the extremal vector and a normalized
functional transform by the distinguished character in the isotropic frame. -/
theorem lemma47SourceCharacter (A : ℕ) (hA : A ≠ 0) (k : Fin R → ℕ) (δ : CompactType A₀)
    (μ : I → ℤ) (hμ : ∀ i, μ i ≤ (A : ℤ))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (v : V δ) (hv : v ≠ 0)
    (hvD : ∀ H : matrixDiagonalLie (n + 1), (ρ δ) (H : Matrix I I ℂ) v =
      matrixRowWeight (n + 1) (fun i ↦ (lemma47SourceWeight e (A : ℤ) k i : ℂ)) H • v) :
    ∃ l : (V δ) →ₗ[ℂ] ℂ, l v = 1 ∧
      (∀ x : D, atPoint (P (p x)).ofConv δ.action v = (χ A k x : ℂ) • v) ∧
      ∀ (x : D) (y : V δ), l (atPoint (P (p x)).ofConv δ.action y) = (χ A k x : ℂ) • l y := by
  let β := lemma47SourceWeight e (A : ℤ) k
  let F := ((pointRepresentation δ.action).comp (P)).comp (p)
  obtain ⟨l, hl, hlD, hlR⟩ := lemma47_original_weight_functional δ μ hδ (A : ℤ) hμ β v hv hvD
  have hdiag (x : D) :
      F (x.1, (x.2.1, 1)) v = (χ A k (x.1, (x.2.1, 1)) : ℂ) • v ∧
      ∀ y, l (F (x.1, (x.2.1, 1)) y) = (χ A k (x.1, (x.2.1, 1)) : ℂ) • l y := by
    let q := P (p (x.1, (x.2.1, 1)))
    let z := fun i ↦ lemma47DiagonalProductValues (fun _ ↦ 1)
      (lemma47RotationParameter x) (lemma47RotationSign x) (e.symm i)
    have hq : ((TauCeti.GeneralLinear.genericMatrix ℂ (n + 1)).map (lemma47NativeCompactHopfEquiv (n + 1))).map
        q.ofConv = Matrix.diagonal fun i ↦ (z i : ℂ) :=
      (lemma47NativeCompactHopfEquiv_atPoint (n + 1) q).trans (framed_rotation_diagonal e d hd he x)
    have h := sourceWeight_diagonal_character e A hA k x
    refine ⟨?_, fun y ↦ ?_⟩
    · exact (lemma47OriginalDiagonalWeight_atNativeDiagonalPoint (n + 1) δ.action β v
        ((lemma47_original_diagonal_units_iff δ.action β v).mp hvD) q.ofConv z hq).trans
          (congrArg (fun c : ℂ ↦ c • v) h)
    · exact (hlD q.ofConv z hq y).trans (congrArg (fun c : ℂ ↦ c • l y) h)
  have hres (q : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)) :
      F (1, (1, q)) v = (χ A k (1, (1, q)) : ℂ) • v ∧
      ∀ y, l (F (1, (1, q)) y) = (χ A k (1, (1, q)) : ℂ) • l y := by
    have hΦ := congrArg WithConv.ofConv (framed_rotation_residual e d hd he q)
    refine ⟨?_, fun y ↦ ?_⟩
    · change atPoint (P (p (1, (1, q)))).ofConv δ.action v = _
      rw [hΦ, sourceWeight_residual_character]
      apply lemma47NativeBlockScalarVector_atPoint e δ.action A v _ q
      intro X
      have h := lemma47_maximal_block_scalar_action (A : ℤ)
        (lemma47_original_weight_cap δ μ hδ (A : ℤ) hμ) β v hvD
        (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ)))
        (fun i j h ↦ (residualBlock_support e (A : ℤ) k X i j h).1)
      change (ρ δ) (Matrix.reindex e e (Matrix.fromBlocks X 0 0 (0 : Matrix W W ℂ))) v = _ at h
      simpa only [residualBlock_trace, Int.cast_natCast] using h
    · change l (atPoint (P (p (1, (1, q)))).ofConv δ.action y) = _
      rw [hΦ, sourceWeight_residual_character]
      apply lemma47NativeBlockScalarFunctional_atPoint e δ.action A l _ q y
      intro X z
      simpa only [residualBlock_trace, Int.cast_natCast] using
        hlR _ (residualBlock_support e (A : ℤ) k X) z
  refine ⟨l, hl, ?_, ?_⟩
  · intro x
    change F x v = _
    have hx : x = (x.1, (x.2.1, 1)) * (1, (1, x.2.2)) := by simp [one_mul x.2.2]
    nth_rw 1 [hx]
    rw [map_mul F, Module.End.mul_apply, (hres x.2.2).1, map_smul, (hdiag x).1, smul_smul,
      mul_comm ((χ A k (1, (1, x.2.2)) : ℂˣ) : ℂ)]
    simpa only [map_mul, Units.val_mul] using congrArg (fun c : D ↦ (χ A k c : ℂ) • v) hx.symm
  · intro x y
    change l (F x y) = _
    have hx : x = (x.1, (x.2.1, 1)) * (1, (1, x.2.2)) := by simp [one_mul x.2.2]
    nth_rw 1 [hx]
    rw [map_mul F, Module.End.mul_apply, (hdiag x).2, (hres x.2.2).2, smul_smul]
    simpa only [map_mul, Units.val_mul] using congrArg (fun c : D ↦ (χ A k c : ℂ) • l y) hx.symm

end ClassicalFPP.SectionFour
