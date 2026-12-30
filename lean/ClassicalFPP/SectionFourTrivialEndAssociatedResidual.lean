import ClassicalFPP.SectionFourTrivialActualEndWall
import ClassicalFPP.SectionFourTrivialAssociatedFibreLie
import ClassicalFPP.SectionFourTrivialTwoLineInducingAction
import ClassicalFPP.SymplecticFiniteDiagonalKilling

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Matrix TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m R j b : ℕ} {I U : Type} [Fintype I] [LinearOrder I] [Fintype U] [DecidableEq U]
    (e : I ⊕ U ≃ Fin n) (ε : Fin n → Bool) (i : I)
    (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (c : Lemma47SplitBlock R j b → ℝ) (hc : ∀ k, 0 < c k) (hi : Function.Injective c)

local notation "Ax" => Fin n ⊕ Fin n
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "x" => lemma47SplitAxis I₀ f c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "A" => symplecticComplexification (I := Fin n)
local notation "σ" => exchangeSignedAxes ε
local notation "ι" => fun a : I ⊕ I ↦ endBlockAxes e (Sum.inl a)
local notation:max "sp" a:arg => LieAlgebra.Symplectic.sp a ℂ
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "F" => (endCayleyLieEquiv (I := I))
local notation "J" => nativeEndWallLie e ε
local notation "C₀" => {z : I // z ≠ i}

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable (q : Fin m ≃ {z : I // z ≠ i}) (z₀ : Fin b) (rev : Bool)
    (hax : ∀ a : Fin m, e (.inl (q a).val) = f (.inl a))
    (hline : e (.inl i) = f (.inr ⟨.inr (.inr z₀), 0⟩))
    (hs : ∀ a : Fin m, ε (e (.inl (q a).val)) = false)
    (hrev : ε (e (.inl i)) = rev)

local notation "d₀" => c (Sum.inr (Sum.inr z₀))
local notation "s₀" => if rev then -d₀ else d₀

include hax hline hs hrev in
/-- The original fine grading on the framed symplectic end block. -/
theorem endWall_originalGrades (a : I ⊕ I) :
    w x (σ (ι a)) = if a = .inl i then s₀ else if a = .inr i then -s₀ else 0 := by
  rcases a with a | a
  · change w x (σ (.inl (e (.inl a)))) = _
    by_cases ha : a = i
    · subst a
      simp only [exchangeSignedAxes, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hrev]
      cases rev <;> simp [OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis, hline]
    · obtain ⟨z,hz⟩ := q.surjective ⟨a,ha⟩
      have he : (q z).val = a := congrArg Subtype.val hz
      rw [← he]
      simp only [exchangeSignedAxes, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hs z]
      simp [OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis, hax z, (q z).property]
  · change w x (σ (.inr (e (.inl a)))) = _
    by_cases ha : a = i
    · subst a
      simp only [exchangeSignedAxes, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hrev]
      cases rev <;> simp [OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis, hline]
    · obtain ⟨z,hz⟩ := q.surjective ⟨a,ha⟩
      have he : (q z).val = a := congrArg Subtype.val hz
      rw [← he]
      simp only [exchangeSignedAxes, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hs z]
      simp [OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis, hax z, (q z).property]

/-- Zero extension of the original residual factor into the fine Levi. -/
def endWall_originalResidualInclusion : sp (Fin m) →ₗ⁅ℂ⁆ l x where
  toLinearMap := (nativeEndWallLie f (fun _ ↦ false)).toLinearMap.codRestrict
    (l x).toSubmodule (fun Y ↦ by
      apply nativeEndWallLie_mem_levi
      rintro (a | a) <;>
        simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes, lemma47SplitAxis,
          OrdinaryInduction.splitDiagonalWeights])
  map_lie' := fun {Y Z} ↦ Subtype.ext ((nativeEndWallLie f (fun _ ↦ false)).map_lie Y Z)

local notation "j₀" => endWall_originalResidualInclusion f c
local notation "Q" => symplecticCoordinateLieReindex q.symm
local notation "F₀" => (endCayleyLieEquiv (I := C₀))

/-- The residual Lie map in the coordinates of the end calculation,
followed by the original zero extension. -/
def endWall_residualFactorLie : sp C₀ →ₗ⁅ℂ⁆ l x :=
  (j₀).comp ((Q).toLieHom.comp (F₀).symm.toLieHom)

local notation "jR" => endWall_residualFactorLie i f c q

variable {a : Fin n → ℝ}

local notation:max "sameGrades" y:arg =>
  (∀ b d : Fin n ⊕ Fin n,
    OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) y b =
      OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) y d ↔
    OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) x b =
      OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) x d)
local notation:max "associatedProjection" y:arg h:arg =>
  ((samePartitionLeviHom x y h).comp (lemma47OriginalSplitLeviProjection n y))

/-- A positive fine fibre disjoint from every active pair has zero end
block after projecting to the original Levi. -/
theorem endWall_associated_inactiveFibre (hp : sameGrades a) (d : ℝ) (hd : ∀ u : I ⊕ I, w x (σ (ι u)) ≠ d)
    (Y : sp I) (hY : J Y ∈ p a) :
    lemma47SplitFibreLieHom x d (associatedProjection a hp ⟨J Y,hY⟩) = 0 := by
  ext a b
  rw [lemma47AssociatedLeviProjection_fibreEntry x _ hp]
  obtain ⟨a',ha⟩ := (σ).surjective a.val
  obtain ⟨b',hb⟩ := (σ).surjective b.val
  rw [← ha, ← hb, nativeEndWallLie_entry]
  obtain ⟨a',rfl⟩ := (endBlockAxes e).surjective a'
  obtain ⟨b',rfl⟩ := (endBlockAxes e).surjective b'
  rw [endSymplecticBlock_entry, Matrix.zero_apply]
  cases a' with
  | inl z => exact ((hd z) (ha ▸ a.property)).elim
  | inr z => cases b' <;> simp

private theorem endWall_residualInclusion_zeroFibre
    (Y : sp (Fin m)) (a b : Fin m ⊕ Fin m) :
    lemma47SplitFibreLieHom x 0 (j₀ Y) (lemma47ZeroSplitFibreEquiv I₀ f c hc a)
      (lemma47ZeroSplitFibreEquiv I₀ f c hc b) = Y.val a b := by
  let ar := endBlockAxes f (.inl a)
  let br := endBlockAxes f (.inl b)
  have h₁ : (lemma47ZeroSplitFibreEquiv I₀ f c hc a).val = ar := by cases a <;> rfl
  have h₂ : (lemma47ZeroSplitFibreEquiv I₀ f c hc b).val = br := by cases b <;> rfl
  change (A (nativeEndWallLie f (fun _ ↦ false) Y)).val _ _ = _
  rw [h₁,h₂]
  have h (b : Ax) : exchangeSignedAxes (fun _ ↦ false) b = b := by
    cases b <;> rfl
  rw [← h ar, ← h br, nativeEndWallLie_entry, endSymplecticBlock_entry]
  simp only [ar, br, Matrix.fromBlocks_apply₁₁]
  cases a <;> cases b <;> simp [endBlockAxes, Equiv.sumSumSumComm, exchangeAxisSign]

set_option maxHeartbeats 500000 in
include hc hax hs in
/-- The projected original residual block is the symplectic residual
quotient of the end stabilizer, in its given Cayley coordinates. -/
theorem endWall_associated_residualProjection (hp : sameGrades a) (Y : endLineStabilizer i)
    (hY : endWallLie e ε ⟨Y.val,Y.property.1⟩ ∈ p a) :
    lemma47SplitFibreLieHom x 0 (associatedProjection a hp ⟨endWallLie e ε ⟨Y.val,Y.property.1⟩,hY⟩) =
      lemma47SplitFibreLieHom x 0 (jR (endResidualLieHom i Y)) := by
  ext a b
  obtain ⟨a,rfl⟩ := (lemma47ZeroSplitFibreEquiv I₀ f c hc).surjective a
  obtain ⟨b,rfl⟩ := (lemma47ZeroSplitFibreEquiv I₀ f c hc).surjective b
  rw [lemma47AssociatedLeviProjection_fibreEntry x _ hp]
  change (A (J ((F).symm ⟨Y.val,Y.property.1⟩))).val _ _ =
    lemma47SplitFibreLieHom x 0 (j₀ (Q ((F₀).symm (endResidualLieHom i Y))))
      (lemma47ZeroSplitFibreEquiv I₀ f c hc a) (lemma47ZeroSplitFibreEquiv I₀ f c hc b)
  rw [endWall_residualInclusion_zeroFibre f c hc]
  let m₀ := (Equiv.sumCongr q q)
  let a' := residualIndex i (m₀ a)
  let b' := residualIndex i (m₀ b)
  have hh (z : Fin m ⊕ Fin m) :
      (lemma47ZeroSplitFibreEquiv I₀ f c hc z).val = σ (ι (residualIndex i (m₀ z))) := by
    rcases z with z | z
    · change Sum.inl (f (.inl z)) = σ (.inl (e (.inl (q z).val)))
      rw [← hax z]
      simp [exchangeSignedAxes, hs z]
    · change Sum.inr (f (.inl z)) = σ (.inr (e (.inl (q z).val)))
      rw [← hax z]
      simp [exchangeSignedAxes, hs z]
  have hsign (z : Fin m ⊕ Fin m) : exchangeAxisSign ε (ι (residualIndex i (m₀ z))) = 1 := by
    rcases z with z | z <;> simp [m₀, residualIndex, endBlockAxes, Equiv.sumSumSumComm,
      exchangeAxisSign, hs]
  rw [hh a, hh b, nativeEndWallLie_entry, endSymplecticBlock_entry, Matrix.fromBlocks_apply₁₁,
    hsign a, hsign b, one_mul, one_mul, symplecticCoordinateLieReindex_apply]
  change ((F).symm ⟨Y.val,Y.property.1⟩).val a' b' =
    ((F₀).symm (endResidualLieHom i Y)).val (m₀ a) (m₀ b)
  rw [endCayleyLieEquiv_symm_matrix, endCayleyLieEquiv_symm_matrix]
  exact congrArg (fun Z : Matrix (C₀ ⊕ C₀) (C₀ ⊕ C₀) ℂ ↦ Z (m₀ a) (m₀ b))
    (endCayley_conjugate_submatrix (fun z : C₀ ↦ z.val) Subtype.val_injective Y.val)

set_option maxHeartbeats 450000 in
theorem endWall_residualInclusion_nonzeroFibre (d : ℝ) (hd : d ≠ 0) (Y : sp (Fin m)) :
    lemma47SplitFibreLieHom x d (j₀ Y) = 0 := by
  have hP : nativeEndWallLie f (fun _ ↦ false) Y ∈ p x :=
    lemma47OriginalSplitLevi_le_parabolic n x (j₀ Y).property
  have he : (samePartitionLeviHom x x (fun _ _ ↦ Iff.rfl))
      (lemma47OriginalSplitLeviProjection n x ⟨nativeEndWallLie f (fun _ ↦ false) Y,hP⟩) = j₀ Y :=
    lemma47OriginalSplitLeviProjection_retraction n x (j₀ Y)
  rw [← he]
  apply endWall_associated_inactiveFibre f (fun _ ↦ false) f c (fun _ _ ↦ Iff.rfl) d _ Y hP
  rintro (k | k) <;>
    simpa [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes,
      OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis] using hd.symm

include hc hi hax hline hs hrev in
private theorem endWall_planeGrade_disjoint (t : Fin R) (u : I ⊕ I) :
    w x (σ (ι u)) ≠ c (.inl t) := by
  have hsep : d₀ ≠ c (.inl t) := hi.ne Sum.inr_ne_inl
  rw [endWall_originalGrades e ε i f c q z₀ rev hax hline hs hrev u]
  have hneg : -d₀ ≠ c (.inl t) :=
    ne_of_lt (by linarith [hc (.inr (.inr z₀)), hc (.inl t)])
  by_cases hplus : u = .inl i
  · rw [if_pos hplus]
    cases rev
    · exact hsep
    · exact hneg
  · rw [if_neg hplus]
    by_cases hminus : u = .inr i
    · rw [if_pos hminus]
      cases rev
      · exact hneg
      · simpa only [Bool.true_eq, if_true, neg_neg] using hsep
    · rw [if_neg hminus]
      exact (hc (.inl t)).ne

set_option maxHeartbeats 550000 in
include hax hline hs hrev in
/-- With every spectator coefficient retained, the inducing Lie action
on the end stabilizer is the action of its residual symplectic quotient. -/
theorem endWall_associated_coefficientAction (hp : sameGrades a)
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ t, 0 < k t)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (Y : endLineStabilizer i) (hY : endWallLie e ε ⟨Y.val,Y.property.1⟩ ∈ p a) :
    let Z := lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
    Z.action (associatedProjection a hp ⟨endWallLie e ε ⟨Y.val,Y.property.1⟩,hY⟩) = Z.action (jR (endResidualLieHom i Y)) := by
  intro Z
  let E₀ : sp I := (F).symm ⟨Y.val, Y.property.1⟩
  have hE₀ : J E₀ ∈ p a := hY
  let X₀ := associatedProjection a hp ⟨J E₀, hE₀⟩
  let Y₀ := jR (endResidualLieHom i Y)
  refine lemma47SplitInducingCoefficient_action_eq_of_derivedProjections f c hc hi aNorm k hk H
    X₀ Y₀ ?_ ?_
  · intro t
    have h₁ : lemma47SplitFibreLieHom x (c (.inl t)) X₀ = 0 :=
      endWall_associated_inactiveFibre (a := a) e ε f c hp _
        (endWall_planeGrade_disjoint e ε i f c hc hi q z₀ rev hax hline hs hrev t) E₀ hE₀
    have h₂ : lemma47SplitFibreLieHom x (c (.inl t)) Y₀ = 0 :=
      endWall_residualInclusion_nonzeroFibre f c (c (.inl t))
        (hc (.inl t)).ne' (Q ((F₀).symm (endResidualLieHom i Y)))
    let reindex := Matrix.reindexAlgEquiv ℂ ℂ (lemma47PositiveSplitFibreEquiv I₀ f c hc hi (.inl t)).symm
    let frame := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2))
    exact congrArg (fun M ↦ RealPlane.planeTracelessProjection (frame (reindex M)))
      (h₁.trans h₂.symm)
  · exact endWall_associated_residualProjection e ε i f c hc q hax hs hp Y hY

end ClassicalFPP.SectionFour
