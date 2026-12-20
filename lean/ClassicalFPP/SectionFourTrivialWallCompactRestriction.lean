import ClassicalFPP.SectionFourLemma47CompactPhase
import ClassicalFPP.SectionFourLemma47MatrixBlockPoints
import ClassicalFPP.SectionFourLemma47IsotropicCompactBlocks
import ClassicalFPP.MatrixDiagonalCentralizerSupport
import ClassicalFPP.SectionFourTrivialWallOrder

/-! The compact wall stabilizer in the native highest-weight coordinates. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

section Native

variable {n : ℕ} (w : Fin n → ℝ)
local notation "B" => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w)
local notation "Q" => WithConv (B →ₐ[ℂ] ℂ)
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points
local notation "r" => lemma47SplitCompactComplexRestriction w

/-- The original compact inclusion followed by the native compact phase. -/
def lemma47SignedWallNativePoint : Q →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (N).comp (BialgHom.mapDomain (r))

/-- A compact point of a signed split stabilizer preserves the sums of
coordinates with equal absolute split values in the native phase. -/
theorem lemma47SignedWallNativePoint_supported {G : Type} (label : Fin n → G)
    (hlabel : ∀ i j, |w i| = |w j| → label i = label j) (p : Q) :
    (lemma47SignedWallNativePoint w p).val ∈ matrixBlockLie label := by
  let X := (lemma47SplitCompactPointsEquiv w p.ofConv).val
  have hX : (compactComplexDefiningMatrix n).map (p.ofConv.comp (r).toAlgHom) = X := rfl
  have hphase : (lemma47SignedWallNativePoint w p).val = X.toBlocks₁₁ + Complex.I • X.toBlocks₁₂ := by
    change ((N) (toConv (p.ofConv.comp (r).toAlgHom))).val = _
    exact (lemma47NativeCompactPhase_matrix (toConv (p.ofConv.comp (r).toAlgHom))).trans
      (congrArg (fun Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
        Y.toBlocks₁₁ + Complex.I • Y.toBlocks₁₂) hX)
  let d := OrdinaryInduction.splitDiagonalWeights (R := ℝ) w
  have hD : ((symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement w)).val).map
      (algebraMap ℂ ℂ) = Matrix.diagonal (fun a ↦ algebraMap ℝ ℂ (d a)) := by
    rw [lemma47ComplexSplitElement_matrix]
    ext i j
    simp [d]
  have hXcomm : Commute X (Matrix.diagonal (fun a ↦ algebraMap ℝ ℂ (d a))) :=
    hD ▸ (lemma47SplitCompactPointsEquiv w p.ofConv).property.2.2
  have hzero := (commute_realDiagonal_iff_support d X).mp hXcomm
  rw [hphase]
  intro i j hij
  have h₁ : X (.inl i) (.inl j) = 0 := by
    apply hzero
    change w i ≠ w j
    exact fun h ↦ hij (hlabel i j (congrArg abs h))
  have h₂ : X (.inl i) (.inr j) = 0 := by
    apply hzero
    change w i ≠ -w j
    exact fun h ↦ hij (hlabel i j ((congrArg abs h).trans (abs_neg (w j))))
  change X (.inl i) (.inl j) + Complex.I • X (.inl i) (.inr j) = 0
  rw [h₁, h₂, smul_zero, add_zero]

/-- The actual compact point homomorphism of a signed wall factors through
the matrix groups of the coarsened compact blocks. -/
theorem exists_lemma47SignedWallNativePoint_factor {G : Type} [Fintype G] [DecidableEq G]
    (label : Fin n → G) (hlabel : ∀ i j, |w i| = |w j| → label i = label j) :
    ∃ F : Q →* matrixBlockPoints label,
      (matrixBlockPointsEmbedding label).comp F = lemma47SignedWallNativePoint w := by
  let P := lemma47SignedWallNativePoint w
  have h (p : Q) : ∃ x : matrixBlockPoints label, matrixBlockPointsEmbedding label x = P p := by
    apply matrixBlockPointsEmbedding_of_supported label
    · exact lemma47SignedWallNativePoint_supported w label hlabel p
    · rw [← map_inv P p]
      exact lemma47SignedWallNativePoint_supported w label hlabel p⁻¹
  choose F hF using h
  let F' : Q →* matrixBlockPoints label :=
    { toFun := F
      map_one' := by
        apply matrixBlockPointsEmbedding_injective label
        rw [hF, map_one, map_one]
      map_mul' := fun p q ↦ by
        apply matrixBlockPointsEmbedding_injective label
        rw [hF, map_mul, map_mul, hF, hF] }
  exact ⟨F', MonoidHom.ext hF⟩

end Native

section Enlarged

variable {r m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "U" => (Fin m ⊕ Sigma I₀)
variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
local notation "fine" => (lemma47ProductBlockLabel (n := r) e)

/-- The isotropic change of axes and its inverse preserve every grouping
of the original compact blocks. -/
theorem lemma47CompactIsotropicFrame_supported {G : Type} (label : Option J₀ → G) :
    (lemma47CompactIsotropicFrame e).val ∈ matrixBlockLie (label ∘ fine) ∧
      ((lemma47CompactIsotropicFrame e)⁻¹).val ∈ matrixBlockLie (label ∘ fine) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  have h (A : ∀ i : J₀, Matrix (I₀ i) (I₀ i) ℂ) :
      E (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (Matrix.blockDiagonal' A)) ∈
        matrixBlockLie (label ∘ fine) := by
    intro i l hil
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective l
    change (E _).submatrix e e x y = 0
    have he (X : Matrix U U ℂ) : (E X).submatrix e e = X := E.symm_apply_apply X
    rw [he]
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨l, y⟩
    · exact False.elim (hil (by simp [lemma47ProductBlockLabel]))
    · rfl
    · rfl
    · have hne : i ≠ l := fun heq ↦ hil (by simp [lemma47ProductBlockLabel, heq])
      change Matrix.blockDiagonal' A ⟨i, x⟩ ⟨l, y⟩ = 0
      exact Matrix.blockDiagonal'_apply_ne _ _ _ hne
  exact ⟨h lemma47CompactFrameBlock, h lemma47CompactFrameBlockInverse⟩

private theorem abs_splitAxis_eq_label_of_grades {G : Type} (ψ : Option J₀ → G)
    (t : J₀ → ℝ) (a : G → ℝ) (hzero : a (ψ none) = 0) (ht : ∀ j, a (ψ (some j)) = |t j|)
    (i : Fin (r + 1)) : |lemma47SplitAxis I₀ e t i| = a ((ψ ∘ fine) i) := by
  obtain ⟨u, rfl⟩ := e.surjective i
  rcases u with u | ⟨j, u⟩
  · simp [lemma47SplitAxis, lemma47ProductBlockLabel, hzero]
  · simpa [lemma47SplitAxis, lemma47ProductBlockLabel] using (ht j).symm

private theorem option_grade_injective {G : Type} (a : G → ℝ) (ha : Function.Injective a)
    (hpos : ∀ j, 0 < a j) : Function.Injective (fun j : Option G ↦ j.elim 0 a) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (ne_of_gt (hpos j) h.symm).elim
  | some i =>
    cases j with
    | none => exact (ne_of_gt (hpos i) h).elim
    | some j => exact congrArg some (ha h)

/-- At a signed exchange wall the native compact action preserves the
two merged blocks and each of the other original compact blocks. -/
theorem lemma47_exchangeWallCompact_supported (t : J₀ → ℝ) (p q : J₀) (hpq : p ≠ q)
    (ht : ∀ i, t i ≠ 0) (hpqval : |t p| = |t q|)
    (he : Function.Injective (fun i : {j : J₀ // j ≠ q} ↦ |t i.val|))
    (x : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis I₀ e t)) →ₐ[ℂ] ℂ)) :
    (lemma47SignedWallNativePoint (lemma47SplitAxis I₀ e t) x).val ∈
      matrixBlockLie ((fun j ↦ j.bind (splitExchangeWallLabels p q hpq)) ∘ fine) := by
  let ψ (j : Option J₀) := j.bind (splitExchangeWallLabels p q hpq)
  let a (j : Option {i : J₀ // i ≠ q}) := j.elim 0 (fun i ↦ |t i.val|)
  have ha : Function.Injective a := option_grade_injective _ he (fun i ↦ abs_pos.mpr (ht i.val))
  have hv (i : J₀) : a (ψ (some i)) = |t i| := by
    by_cases h : i = q
    · subst i
      simpa [ψ, a, splitExchangeWallLabels] using hpqval
    · simp [ψ, a, splitExchangeWallLabels, h]
  apply lemma47SignedWallNativePoint_supported _ (ψ ∘ fine) _ x
  intro i j h
  apply ha
  rw [← abs_splitAxis_eq_label_of_grades e ψ t a rfl hv i,
    ← abs_splitAxis_eq_label_of_grades e ψ t a rfl hv j, h]

/-- At a signed end wall the native compact action preserves the enlarged
residual block and each of the other original compact blocks. -/
theorem lemma47_endWallCompact_supported (t : J₀ → ℝ) (p : J₀) (hp : t p = 0)
    (ht : ∀ i, i ≠ p → t i ≠ 0)
    (he : Function.Injective (fun i : {j : J₀ // j ≠ p} ↦ |t i.val|))
    (x : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis I₀ e t)) →ₐ[ℂ] ℂ)) :
    (lemma47SignedWallNativePoint (lemma47SplitAxis I₀ e t) x).val ∈
      matrixBlockLie ((fun j ↦ j.bind (splitEndWallLabels p)) ∘ fine) := by
  let ψ (j : Option J₀) := j.bind (splitEndWallLabels p)
  let a (j : Option {i : J₀ // i ≠ p}) := j.elim 0 (fun i ↦ |t i.val|)
  have ha : Function.Injective a := option_grade_injective _ he (fun i ↦ abs_pos.mpr (ht i.val i.property))
  have hv (i : J₀) : a (ψ (some i)) = |t i| := by
    by_cases h : i = p
    · subst i
      simp [ψ, a, splitEndWallLabels, hp]
    · simp [ψ, a, splitEndWallLabels, h]
  apply lemma47SignedWallNativePoint_supported _ (ψ ∘ fine) _ x
  intro i j h
  apply ha
  rw [← abs_splitAxis_eq_label_of_grades e ψ t a rfl hv i,
    ← abs_splitAxis_eq_label_of_grades e ψ t a rfl hv j, h]

/-- The compact action in the same isotropic frame as Lemma 4.7 factors
through the same coarsened matrix blocks. -/
theorem exists_lemma47FramedWallCompact_factor {G : Type} [Fintype G] [DecidableEq G]
    (label : Option J₀ → G) (w : Fin (r + 1) → ℝ)
    (hlabel : ∀ i j, |w i| = |w j| → (label ∘ fine) i = (label ∘ fine) j) :
    ∃ F : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) →ₐ[ℂ] ℂ) →*
        matrixBlockPoints (label ∘ fine),
      (matrixBlockPointsEmbedding (label ∘ fine)).comp F =
        (MulAut.conj (lemma47CompactIsotropicFrame e)⁻¹).toMonoidHom.comp
          (lemma47SignedWallNativePoint w) := by
  obtain ⟨P, hP⟩ := exists_lemma47SignedWallNativePoint_factor w (label ∘ fine) hlabel
  let g := lemma47CompactIsotropicFrame e
  have hg := lemma47CompactIsotropicFrame_supported e label
  obtain ⟨k, hk⟩ := matrixBlockPointsEmbedding_of_supported (label ∘ fine) g hg.1 hg.2
  refine ⟨(MulAut.conj k⁻¹).toMonoidHom.comp P, MonoidHom.ext fun p ↦ ?_⟩
  have hp : matrixBlockPointsEmbedding (label ∘ fine) (P p) = lemma47SignedWallNativePoint w p :=
    DFunLike.congr_fun hP p
  change matrixBlockPointsEmbedding (label ∘ fine) (k⁻¹ * P p * (k⁻¹)⁻¹) =
    g⁻¹ * lemma47SignedWallNativePoint w p * (g⁻¹)⁻¹
  rw [inv_inv, inv_inv, map_mul, map_mul, map_inv, hk, hp]

end Enlarged
end ClassicalFPP.SectionFour
