import ClassicalFPP.SectionFourTrivialEndCartanConjugation
import ClassicalFPP.SectionFourTrivialEndCompactTangent
import ClassicalFPP.SectionFourTrivialPrescribedEndStages
import ClassicalFPP.SectionFourTrivialSignedWallPointTransport

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

private theorem conjugateQuarterTurn_matrix
    {R : Type*} [Ring R] (c cInv j q x : R)
    (hInv : cInv * c = 1) (hQ : c * j * cInv = q) :
    cInv * ((-q) * x * q) * c = (-j) * (cInv * x * c) * j := by
  rw [← hQ]
  calc
    _ = -(cInv * c) * j * cInv * x * c * j * (cInv * c) := by noncomm_ring
    _ = _ := by rw [hInv]; simp [mul_assoc]

variable {n m R j b : ℕ}

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "sp" => LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n) (q : Fin b) (y : Fin n → ℝ)

local notation "e" => prescribedEndFrame f q
local notation:max "ε" s:arg => prescribedEndSign f q s
local notation:max "σ" s:arg => exchangeSignedAxes (ε s)
local notation:max "ι" u:arg => endBlockAxes e (Sum.inl u)
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
local notation "P" => lemma47SplitLeviPair y
local notation "r" => lemma47SplitCompactComplexRestriction y
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points

/-- The quarter turns on the residual end axes, fixing the active
line and all other factors. -/
def prescribedEndResidualTurn : Fin n → Bool :=
  fun a ↦ decide (∃ i : Fin m, f (.inl i) = a)

local notation "δ" => prescribedEndResidualTurn f
local notation:max "Q" s:arg => MixedCartanCoordinates.complexifyGroup (splitFlagSignChange s)

private theorem endQuarterSigns (a : Fin n) :
    (ε true a || δ a) = decide (a ∈ Set.range (prescribedEndAxes f q)) := by
  by_cases h : a = e (.inl (Fin.last m))
  · subst a
    have hmem : e (.inl (Fin.last m)) ∈ Set.range (prescribedEndAxes f q) := ⟨Fin.last m, rfl⟩
    rw [prescribedEndSign_line, Bool.true_or, decide_eq_true hmem]
  · have h' : a ∈ Set.range (prescribedEndAxes f q) ↔ ∃ i : Fin m, f (.inl i) = a := by
      constructor
      · rintro ⟨i,hi⟩
        change e (.inl i) = a at hi
        induction i using Fin.lastCases with
        | last => exact (h hi.symm).elim
        | cast i => exact ⟨i, (prescribedEndFrame_residual f q i).symm.trans hi⟩
      · rintro ⟨i,hi⟩
        exact ⟨i.castSucc, (prescribedEndFrame_residual f q i).trans hi⟩
    simp only [prescribedEndSign, if_neg h, Bool.false_or, prescribedEndResidualTurn, h']

private theorem endQuarterSign_disjoint (a : Fin n) (h : ε true a = true) : δ a = false := by
  have he : a = e (.inl (Fin.last m)) := by simpa [prescribedEndSign] using h
  subst a
  simp [prescribedEndResidualTurn,prescribedEndFrame_line,f.injective.eq_iff]

private theorem endQuarterSign_full :
    let E := Matrix.reindexAlgEquiv ℂ ℂ (endBlockAxes e)
    let δ₀ : Fin n → Bool := fun a ↦ decide (a ∈ Set.range (prescribedEndAxes f q))
    (Q δ₀).val =
      E (Matrix.fromBlocks (Matrix.J (Fin (m + 1)) ℂ) 0 0
        (1 : Matrix ({k : Fin n // k ∉ Set.range (prescribedEndAxes f q)} ⊕
          {k : Fin n // k ∉ Set.range (prescribedEndAxes f q)}) _ ℂ)) := by
  intro E δ₀
  let K := {k : Fin n // k ∉ Set.range (prescribedEndAxes f q)}
  let P₀ := Matrix.fromBlocks (Matrix.J (Fin (m + 1)) ℂ) 0 0 (1 : Matrix (K ⊕ K) (K ⊕ K) ℂ)
  have hActive (i : Fin (m + 1)) : δ₀ (e (.inl i)) = true :=
    decide_eq_true (show e (.inl i) ∈ Set.range (prescribedEndAxes f q) from ⟨i,rfl⟩)
  have hRest (i : {k : Fin n // k ∉ Set.range (prescribedEndAxes f q)}) : δ₀ (e (.inr i)) = false :=
    decide_eq_false_iff_not.mpr i.property
  ext u z
  obtain ⟨u,rfl⟩ := (endBlockAxes e).surjective u
  obtain ⟨z,rfl⟩ := (endBlockAxes e).surjective z
  change (Q δ₀).val (endBlockAxes e u) (endBlockAxes e z) =
    P₀ ((endBlockAxes e).symm (endBlockAxes e u)) ((endBlockAxes e).symm (endBlockAxes e z))
  simp only [Equiv.symm_apply_apply]
  rcases u with (u | u) | (u | u) <;> rcases z with (z | z) | (z | z)
  all_goals
    simp [P₀, MixedCartanCoordinates.complexifyGroup, splitFlagSignChange, splitFlagSignChangeMatrix,
      endBlockAxes, Equiv.sumSumSumComm, Matrix.J, Matrix.one_apply, Matrix.diagonal_apply,
      (e).injective.eq_iff, hActive, hRest]
  all_goals split <;> simp_all

/-- The residual quarter turn is an actual point of the coarsened
algebraic compact stabilizer. -/
theorem exists_prescribedEndResidualTurn_point
    (hz : ∀ i : Fin (m + 1), y (e (.inl i)) = 0) :
    ∃ p : WithConv (B →ₐ[ℂ] ℂ), BialgHom.mapDomain r p = wallSignCompactPoint δ := by
  let u₀ : Fin (m + 1) → ℂ := fun i ↦ if i = Fin.last m then 1 else -Complex.I
  let u₁ : Fin (m + 1) → ℂ := fun i ↦ if i = Fin.last m then 1 else Complex.I
  have hu : Matrix.diagonal u₀ * Matrix.diagonal u₁ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i = Fin.last m <;> simp [u₀,u₁,hi,Complex.I_sq]
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  let u : Matrix.GeneralLinearGroup (Fin (m + 1)) ℂ :=
    ⟨Matrix.diagonal u₀, Matrix.diagonal u₁, hu, mul_eq_one_comm.mp hu⟩
  obtain ⟨p,hp⟩ := exists_endWallCompactPoint e y hz u
  refine ⟨p,lemma47NativePoint_injective n (Units.ext ?_)⟩
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  change (lemma47SignedWallNativePoint y p).val.submatrix e e =
    (N (wallSignCompactPoint δ)).val.submatrix e e
  rw [hp,wallSignCompactPoint_native]
  have hres (i : Fin (m + 1)) : δ (e (.inl i)) = decide (i ≠ Fin.last m) := by
    induction i using Fin.lastCases
    · simp [prescribedEndResidualTurn,prescribedEndFrame_line,f.injective.eq_iff]
    · simp [prescribedEndResidualTurn,prescribedEndFrame_residual]
  have hrest (u : {k : Fin n // k ∉ Set.range (prescribedEndAxes f q)}) : δ (e (.inr u)) = false := by
    apply decide_eq_false_iff_not.mpr
    rintro ⟨i,hi⟩
    apply u.property
    exact ⟨i.castSucc, (prescribedEndFrame_residual f q i).trans hi⟩
  ext (i | i) (j | j) <;>
    simp [u,u₀,Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.one_apply,(e).injective.eq_iff,hres,hrest]

set_option maxHeartbeats 1200000 in
/-- At the signed end target, conjugation by the residual quarter
turn corrects the chart obtained by turning the full end block. -/
theorem prescribedEndTarget_adjoint
    (hzero : ∀ (side : Bool) (u : Fin (m + 1) ⊕ Fin (m + 1)), w y (σ side (ι u)) = 0)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (hp : BialgHom.mapDomain r p = wallSignCompactPoint δ)
    (X : sp) :
    atPoint p.ofConv (P).adjoint
      (endWallLeviLie e (ε false) y (hzero false) (endCompactQuarterTurnLieEquiv (Fin (m + 1)) X)) =
      endWallLeviLie e (ε true) y (hzero true) X := by
  let Qr := Q δ
  let Ql := Q (ε true)
  let E := Matrix.reindexAlgEquiv ℂ ℂ (endBlockAxes e)
  let Y := endCayleyLieEquiv.symm X
  let B₀ := (endSymplecticBlock e Y).val
  let Qa := Q (fun a ↦ ε true a || δ a)
  have hprod : Qa = Ql * Qr := by
    rw [← map_mul,splitFlagSignChange_disjoint _ _ (endQuarterSign_disjoint f q)]
  have hQ : Qa.val = E (Matrix.fromBlocks (Matrix.J (Fin (m + 1)) ℂ) 0 0
      (1 : Matrix ({k : Fin n // k ∉ Set.range (prescribedEndAxes f q)} ⊕
        {k : Fin n // k ∉ Set.range (prescribedEndAxes f q)}) _ ℂ)) := by
    have hmask : (fun a ↦ ε true a || δ a) =
        (fun a ↦ decide (a ∈ Set.range (prescribedEndAxes f q))) := funext (endQuarterSigns f q)
    change (Q (fun a ↦ ε true a || δ a)).val = _
    rw [hmask]
    exact endQuarterSign_full f q
  have hQinv : Qa⁻¹.val = E (Matrix.fromBlocks (-Matrix.J (Fin (m + 1)) ℂ) 0 0
      (1 : Matrix ({k : Fin n // k ∉ Set.range (prescribedEndAxes f q)} ⊕
        {k : Fin n // k ∉ Set.range (prescribedEndAxes f q)}) _ ℂ)) := by
    have h : Qa.val * Qa⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel Qa)
    let T := E (Matrix.fromBlocks (-Matrix.J (Fin (m + 1)) ℂ) 0 0
      (1 : Matrix ({k : Fin n // k ∉ Set.range (prescribedEndAxes f q)} ⊕
        {k : Fin n // k ∉ Set.range (prescribedEndAxes f q)}) _ ℂ))
    have hT : T * Qa.val = 1 := by
      rw [hQ,← map_mul,← map_one E]
      simp [T,Matrix.fromBlocks_multiply,Matrix.J_squared]
    calc
      _ = (T * Qa.val) * Qa⁻¹.val := by rw [hT,Matrix.one_mul]
      _ = T := by rw [Matrix.mul_assoc,h,Matrix.mul_one]
  have hθ : (endCayleyLieEquiv.symm (endCompactQuarterTurnLieEquiv (Fin (m + 1)) X)).val =
      (-Matrix.J (Fin (m + 1)) ℂ) * Y.val * Matrix.J (Fin (m + 1)) ℂ := by
    change _ = (-Matrix.J (Fin (m + 1)) ℂ) * (endCayleyLieEquiv.symm X).val *
      Matrix.J (Fin (m + 1)) ℂ
    simp only [endCayleyLieEquiv_symm_matrix, endCompactQuarterTurnLieEquiv_matrix]
    exact conjugateQuarterTurn_matrix (endCayleyMatrix (Fin (m + 1)))
      (endCayleyInverse (Fin (m + 1))) (Matrix.J (Fin (m + 1)) ℂ)
      (endCompactQuarterTurn (Fin (m + 1))) X.val
      endCayley_inverse_mul (endCayley_quarterTurn_conjugate (Fin (m + 1)))
  have hE : (endSymplecticBlock e
      (endCayleyLieEquiv.symm (endCompactQuarterTurnLieEquiv (Fin (m + 1)) X))).val =
        Qa⁻¹.val * B₀ * Qa.val := by
    rw [hQ,hQinv]
    change E (Matrix.fromBlocks _ 0 0 0) =
      E _ * E (Matrix.fromBlocks Y.val 0 0 0) * E _
    rw [← map_mul,← map_mul,hθ]
    simp [Matrix.fromBlocks_multiply]
  have hstart : ε false = (fun _ ↦ false) := by
    funext a
    simp [prescribedEndSign]
  have hfalse (T : sp) :
      (symplecticComplexification
        (endWallLeviLie e (ε false) y (hzero false) T).val).val =
        (endSymplecticBlock e (endCayleyLieEquiv.symm T)).val := by
    change (symplecticComplexification
      (nativeEndWallLie e (ε false) (endCayleyLieEquiv.symm T))).val = _
    rw [hstart]
    exact congrArg Subtype.val (endSymplecticBlock_unsigned e (endCayleyLieEquiv.symm T))
  have htrue : (symplecticComplexification (endWallLeviLie e (ε true) y (hzero true) X).val).val =
      Ql⁻¹.val * B₀ * Ql.val := by
    change (symplecticComplexification (symplecticComplexification.symm
      (exchangeSignChangeLieEquiv (ε true) (endSymplecticBlock e Y)))).val = _
    rw [LieEquiv.apply_symm_apply,exchangeSignChangeLieEquiv_matrix]
  apply Subtype.ext
  let Z := endWallLeviLie e (ε false) y (hzero false)
    (endCompactQuarterTurnLieEquiv (Fin (m + 1)) X)
  have hcol := atPoint_natural p.ofConv (lemma47OriginalSplitLeviLie n y).incl.toLinearMap
    (lemma47SplitLeviPair_adjoint y) Z
  change atPoint p.ofConv (corestrictRationalComodule (r).toCoalgHom (compactOriginalAdjoint n))
    Z.val = (atPoint p.ofConv (P).adjoint Z).val at hcol
  rw [pairCoordinate_corestrict_atPoint] at hcol
  change (atPoint p.ofConv (P).adjoint Z).val = _
  rw [← hcol]
  apply symplecticComplexification.injective
  apply Subtype.ext
  let k := BialgHom.mapDomain r p
  change (symplecticComplexification (atPoint k.ofConv (compactOriginalAdjoint n) Z.val)).val = _
  rw [compactOriginalAdjoint_atPoint n k Z.val]
  let D := compactSymplecticDefiningPoints n
  let residual := wallSignCompactPoint δ
  have hp' : k = residual := hp
  have hD : (D residual).val = Qr := wallSignCompactPoint_matrix δ
  have hDinv : (D residual⁻¹).val = Qr⁻¹ := by
    have h := congrArg (fun g : symplecticComplexCompact («I» := Fin n) ↦ g.val) (map_inv D residual)
    exact h.trans (congrArg (fun g : Matrix.symplecticGroup (Fin n) ℂ ↦ g⁻¹) hD)
  change (D k).val.val * (symplecticComplexification Z.val).val * (D k⁻¹).val.val =
    (symplecticComplexification (endWallLeviLie e (ε true) y (hzero true) X).val).val
  rw [hp', hD, hDinv, show (symplecticComplexification Z.val).val = Qa⁻¹.val * B₀ * Qa.val from
    (hfalse _).trans hE, htrue, hprod]
  let toUnits := (Matrix.symplecticGroup (Fin n) ℂ).subtype.toHomUnits
  have hval (g : Matrix.symplecticGroup (Fin n) ℂ) : (toUnits g).val = g.val := rfl
  have hsplit := endQuarterTurn_split_conjugation (toUnits Ql) (toUnits Qr) B₀
  simpa only [← map_mul toUnits, ← map_inv toUnits, hval] using hsplit

end ClassicalFPP.SectionFour
