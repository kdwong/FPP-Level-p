import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialAssociatedFibreLie
import ClassicalFPP.SectionFourTrivialTwoLineInducingAction
import ClassicalFPP.SectionFourPlaneInverseTranspose
import ClassicalFPP.SectionFourTrivialPlaneIndexedSpectrum
import ClassicalFPP.SectionFourLemma47PlaneInducingWeight
import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp

variable {n m R j b : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin 3 ⊕ I ≃ Fin n) (ε : Fin n → Bool)
    (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (c : Lemma47SplitBlock R j b → ℝ) (hc : ∀ i, 0 < c i) (hi : Function.Injective c)

local notation "A" => symplecticComplexification (I := Fin n)
local notation "Ax" => Fin n ⊕ Fin n
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "J₀" => Lemma47SplitBlock R j b
local notation "x" => lemma47SplitAxis I₀ f c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "L" a => lemma47SplitLeviPair a
local notation "l" a => lemma47OriginalSplitLeviLie n a
local notation "p" a => lemma47OriginalSplitParabolicLie n a
local notation "exchangeLie" => (signedExchangeSymplecticLieBlock e ε)
local notation "σ" => exchangeSignedAxes ε
local notation:max "axisPos" i:arg => σ (Sum.inl (e (Sum.inl i)))
local notation:max "axisNeg" i:arg => σ (Sum.inr (e (Sum.inl i)))
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "embed" => exchangeBlockLieHom
  (finSumFinEquiv : (Fin 2 ⊕ Fin 1) ≃ Fin 3)
local notation "π" => fun Y : Mat ↦ Y.submatrix Fin.castSucc Fin.castSucc

variable (p₀ : Fin R) (ℓ₀ : Fin j ⊕ Fin b) (sₚ sₗ : Bool)
    (haxes : ∀ i : Fin 2, e (.inl i.castSucc) = f (.inr ⟨.inl p₀, i⟩))
    (haxℓ : e (.inl 2) = f (.inr ⟨.inr ℓ₀, 0⟩))
    (hsₚ : ∀ i : Fin 2, ε (e (.inl i.castSucc)) = sₚ)
    (hsₗ : ε (e (.inl 2)) = sₗ)

include haxes hsₚ in
theorem associatedPlaneWall_grade_plane (i : Fin 2) :
    w x (axisPos i.castSucc) = if sₚ then -c (.inl p₀) else c (.inl p₀) := by
  simp only [exchangeSignedAxes, Equiv.coe_fn_mk, Sum.elim_inl, hsₚ i]
  cases sₚ <;> simp [haxes i,
    OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis]

include haxℓ hsₗ in
theorem associatedPlaneWall_grade_line :
    w x (axisPos 2) = if sₗ then -c (.inr ℓ₀) else c (.inr ℓ₀) := by
  simp only [exchangeSignedAxes, Equiv.coe_fn_mk, Sum.elim_inl, hsₗ]
  cases sₗ <;> simp [haxℓ,
    OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis]

private theorem associatedPlaneWall_opposite_grade (i : Fin 3) :
    w x (axisNeg i) = -w x (axisPos i) := by
  cases h : ε (e (.inl i)) <;>
    simp [exchangeSignedAxes, OrdinaryInduction.splitDiagonalWeights, h]

private theorem planeMatrix_of_ne_last (i : Fin 3) (h : i ≠ 2) :
    ∃ j : Fin 2, j.castSucc = i := by
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact (h rfl).elim

private theorem planeMatrix_embedding_entry (Y : M₂) (i j : Fin 2) :
    embed Y i.castSucc j.castSucc = Y i j := by
  change exchangeBlockMatrix (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) Y
    (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = _
  simp [exchangeBlockMatrix]

private theorem planeMatrix_embedding_support (Y : M₂) (i j : Fin 3)
    (h : embed Y i j ≠ 0) : i ≠ 2 ∧ j ≠ 2 := by
  obtain ⟨a, b, ha, hb, _⟩ := exchangeBlockMatrix_nonzero
    (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) Y i j h
  subst i; subst j
  fin_cases a <;> fin_cases b <;> decide

include haxes hsₚ in
/-- The derived plane is embedded in the original fine Levi using the
same choice of signed axes as the active exchange. -/
def associatedPlaneWall_fineLeviInclusion : M₂ →ₗ⁅ℂ⁆ l x where
  toLinearMap := ((exchangeLie).comp embed).toLinearMap.codRestrict (l x).toSubmodule (fun Y ↦ by
    change exchangeLie (embed Y) ∈ l x
    refine signedExchangeSymplecticLieBlock_mem_levi_of_support e ε x (embed Y) ?_
    intro i j h
    obtain ⟨h₁,h₂⟩ := planeMatrix_embedding_support Y i j h
    obtain ⟨i,rfl⟩ := planeMatrix_of_ne_last i h₁
    obtain ⟨j,rfl⟩ := planeMatrix_of_ne_last j h₂
    rw [associatedPlaneWall_grade_plane e ε f c p₀ sₚ haxes hsₚ,
      associatedPlaneWall_grade_plane e ε f c p₀ sₚ haxes hsₚ])
  map_lie' := fun {Y Z} ↦ Subtype.ext (((exchangeLie).comp embed).map_lie Y Z)

local notation "jₚ" => associatedPlaneWall_fineLeviInclusion e ε f c p₀ sₚ haxes hsₚ

variable {a : Fin n → ℝ}

local notation:max "sameGrades" y:arg =>
  (∀ i j : Fin n ⊕ Fin n,
    OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) y i =
      OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) y j ↔
    OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) x i =
      OrdinaryInduction.splitDiagonalWeights (I := Fin n) (R := ℝ) x j)
local notation:max "projectLevi" y:arg h:arg =>
  ((samePartitionLeviHom x y h).comp (lemma47OriginalSplitLeviProjection n y))
local notation "α" => lemma47PositiveSplitFibreEquiv I₀ f c hc hi (Sum.inl p₀)
local notation "Q" => lemma47SplitPositiveLieProjection I₀ f c hc hi (Sum.inl p₀)

include haxes hsₚ in
theorem associatedPlaneWall_activeBlock (hpart : sameGrades a) (Y : Mat) (hY : exchangeLie Y ∈ p a) :
    Q (projectLevi a hpart ⟨exchangeLie Y, hY⟩) = if sₚ then negativeTransposeLieEquiv 2 (π Y) else π Y := by
  apply Matrix.ext
  intro i j
  change lemma47SplitFibreLieHom x (c (.inl p₀)) (projectLevi a hpart ⟨exchangeLie Y,hY⟩) (α i) (α j) = _
  rw [lemma47AssociatedLeviProjection_fibreEntry x a hpart]
  change (A (exchangeLie Y)).val (.inl (f (.inr ⟨.inl p₀, i⟩))) (.inl (f (.inr ⟨.inl p₀, j⟩))) = _
  rw [← haxes i, ← haxes j, signedExchange_originalPositiveEntry e ε Y sₚ _ _ (hsₚ i) (hsₚ j)]
  cases sₚ <;> rfl

include haxes hsₚ in
theorem associatedPlaneWall_embeddedBlock (Y : M₂) :
    Q (jₚ Y) = if sₚ then negativeTransposeLieEquiv 2 Y else Y := by
  have hp : exchangeLie (embed Y) ∈ p x :=
    lemma47OriginalSplitLevi_le_parabolic n x (jₚ Y).property
  have h := associatedPlaneWall_activeBlock e ε f c hc hi p₀ sₚ haxes hsₚ (fun _ _ ↦ Iff.rfl)
    (embed Y) hp
  have h₁ : (samePartitionLeviHom x x (fun _ _ ↦ Iff.rfl))
      (lemma47OriginalSplitLeviProjection n x ⟨exchangeLie (embed Y), hp⟩) = jₚ Y := by
    change lemma47OriginalSplitLeviProjection n x
      (LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n x) (jₚ Y)) = jₚ Y
    exact lemma47OriginalSplitLeviProjection_retraction n x _
  have h₂ : π (embed Y) = Y :=
    Matrix.ext (planeMatrix_embedding_entry Y)
  rw [← h₁]
  simpa only [LieHom.comp_apply, h₂] using h

include hc haxes haxℓ hsₚ hsₗ in
theorem associatedPlaneWall_inactiveFibre (hpart : sameGrades a) (d : ℝ)
    (hP : c (.inl p₀) ≠ d) (hℓ : c (.inr ℓ₀) ≠ d) (hd : 0 ≤ d)
    (Y : Mat) (hY : exchangeLie Y ∈ p a) :
    lemma47SplitFibreLieHom x d (projectLevi a hpart ⟨exchangeLie Y,hY⟩) = 0 := by
  refine signedExchange_associatedFibreLieHom_eq_zero e ε x a hpart d ?_ Y hY
  intro i
  rw [associatedPlaneWall_opposite_grade e ε f c i]
  by_cases h : i = 2
  · subst i
    rw [associatedPlaneWall_grade_line e ε f c ℓ₀ sₗ haxℓ hsₗ]
    cases sₗ <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true, neg_neg] <;>
      exact ⟨by first | exact hℓ | linarith [hc (.inr ℓ₀)],
        by first | exact hℓ | linarith [hc (.inr ℓ₀)]⟩
  · obtain ⟨i,rfl⟩ := planeMatrix_of_ne_last i h
    rw [associatedPlaneWall_grade_plane e ε f c p₀ sₚ haxes hsₚ]
    cases sₚ <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true, neg_neg] <;>
      exact ⟨by first | exact hP | linarith [hc (.inl p₀)],
        by first | exact hP | linarith [hc (.inl p₀)]⟩

include haxes hsₚ in
theorem associatedPlaneWall_embeddedDerived (Y : M₂) :
    lemma47SplitDerivedPlaneProjection I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2)) (jₚ Y) =
      if sₚ then planeInverseTransposeLieEquiv (planeTracelessProjection Y)
      else planeTracelessProjection Y := by
  change planeTracelessProjection (Q (jₚ Y)) = _
  rw [associatedPlaneWall_embeddedBlock e ε f c hc hi p₀ sₚ haxes hsₚ]
  cases sₚ
  · rfl
  · exact planeTracelessProjection_inverseTranspose Y

include hc haxes haxℓ hsₚ hsₗ in
theorem associatedPlaneWall_embeddedInactiveFibre (d : ℝ)
    (hP : c (.inl p₀) ≠ d) (hℓ : c (.inr ℓ₀) ≠ d) (hd : 0 ≤ d) (Y : M₂) :
    lemma47SplitFibreLieHom x d (jₚ Y) = 0 := by
  have hpar : exchangeLie (embed Y) ∈ p x :=
    lemma47OriginalSplitLevi_le_parabolic n x (jₚ Y).property
  have hProj : (samePartitionLeviHom x x (fun _ _ ↦ Iff.rfl))
      (lemma47OriginalSplitLeviProjection n x ⟨exchangeLie (embed Y), hpar⟩) = jₚ Y :=
    lemma47OriginalSplitLeviProjection_retraction n x (jₚ Y)
  rw [← hProj]
  exact associatedPlaneWall_inactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
    (fun _ _ ↦ Iff.rfl) d hP hℓ hd (embed Y) hpar

include haxes haxℓ hsₚ hsₗ in
/-- The active plane action on the full inducing coefficient factors
through the traceless projection. -/
theorem lemma47AssociatedPlaneWall_coefficientAction_traceless
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) (Y : M₂) :
    let Z := lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
    Z.action (jₚ (planeTracelessProjection Y).val) = Z.action (jₚ Y) := by
  intro Z
  apply lemma47SplitInducingCoefficient_action_eq_of_derivedProjections f c hc hi aNorm k hk H
  · intro i
    by_cases h : i = p₀
    · subst i
      rw [associatedPlaneWall_embeddedDerived e ε f c hc hi p₀ sₚ haxes hsₚ,
        associatedPlaneWall_embeddedDerived e ε f c hc hi p₀ sₚ haxes hsₚ,
        planeTracelessProjection_val]
    · have hp : c (.inl p₀) ≠ c (.inl i) := hi.ne (fun he ↦ h (Sum.inl.inj he).symm)
      have hℓ : c (.inr ℓ₀) ≠ c (.inl i) := hi.ne Sum.inr_ne_inl
      have hz (T : M₂) :=
        associatedPlaneWall_embeddedInactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
          _ hp hℓ (hc (.inl i)).le T
      unfold lemma47SplitDerivedPlaneProjection
      simp only [LieHom.comp_apply]
      change planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2)))
        ((Matrix.reindexAlgEquiv ℂ ℂ (lemma47PositiveSplitFibreEquiv I₀ f c hc hi (.inl i)).symm)
          (lemma47SplitFibreLieHom x (c (.inl i)) (jₚ (planeTracelessProjection Y).val)))) =
        planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2)))
        ((Matrix.reindexAlgEquiv ℂ ℂ (lemma47PositiveSplitFibreEquiv I₀ f c hc hi (.inl i)).symm)
          (lemma47SplitFibreLieHom x (c (.inl i)) (jₚ Y))))
      rw [hz, hz]
  · rw [associatedPlaneWall_embeddedInactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
      0 (hc _).ne' (hc _).ne' le_rfl (planeTracelessProjection Y).val,
      associatedPlaneWall_embeddedInactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
        0 (hc _).ne' (hc _).ne' le_rfl Y]

include haxes haxℓ hsₚ hsₗ in
/-- The full fine coefficient sees the derived plane block on the active
three-dimensional exchange, with the signed axes and every spectator
factor retained. -/
theorem lemma47AssociatedPlaneWall_coefficientAction
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (hpart : sameGrades a) (Y : Mat) (hY : exchangeLie Y ∈ p a) :
    let Z := lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
    Z.action (projectLevi a hpart ⟨exchangeLie Y,hY⟩) = Z.action (jₚ (π Y)) := by
  intro Z
  have h₀ : exchangeLie (embed (π Y)) ∈ p x :=
    lemma47OriginalSplitLevi_le_parabolic n x (jₚ (π Y)).property
  have h₁ : (samePartitionLeviHom x x (fun _ _ ↦ Iff.rfl))
      (lemma47OriginalSplitLeviProjection n x ⟨exchangeLie (embed (π Y)), h₀⟩) = jₚ (π Y) := by
    exact lemma47OriginalSplitLeviProjection_retraction n x (jₚ (π Y))
  apply lemma47SplitInducingCoefficient_action_eq_of_derivedProjections f c hc hi aNorm k hk H
  · intro i
    by_cases h : i = p₀
    · subst i
      change planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2))) (Q _)) =
        planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2))) (Q _))
      rw [associatedPlaneWall_activeBlock e ε f c hc hi p₀ sₚ haxes hsₚ hpart Y hY,
        associatedPlaneWall_embeddedBlock e ε f c hc hi p₀ sₚ haxes hsₚ]
    · have hp : c (.inl p₀) ≠ c (.inl i) := hi.ne (fun hh ↦ h (Sum.inl.inj hh).symm)
      have hℓ : c (.inr ℓ₀) ≠ c (.inl i) := hi.ne Sum.inr_ne_inl
      have ha := associatedPlaneWall_inactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
        hpart _ hp hℓ (hc (.inl i)).le Y hY
      have hb := associatedPlaneWall_inactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
        (fun _ _ ↦ Iff.rfl) _ hp hℓ (hc (.inl i)).le (embed (π Y)) h₀
      simp only [LieHom.comp_apply, h₁] at hb
      unfold lemma47SplitDerivedPlaneProjection
      simp only [LieHom.comp_apply]
      change planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2)))
        ((Matrix.reindexAlgEquiv ℂ ℂ (lemma47PositiveSplitFibreEquiv I₀ f c hc hi (.inl i)).symm)
          (lemma47SplitFibreLieHom x (c (.inl i)) (projectLevi a hpart ⟨exchangeLie Y,hY⟩)))) =
        planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2)))
        ((Matrix.reindexAlgEquiv ℂ ℂ (lemma47PositiveSplitFibreEquiv I₀ f c hc hi (.inl i)).symm)
          (lemma47SplitFibreLieHom x (c (.inl i)) (jₚ (π Y)))))
      rw [ha, hb]
  · have hzero := associatedPlaneWall_inactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ hpart 0 (hc _).ne' (hc _).ne' le_rfl Y hY
    have hzero' := associatedPlaneWall_embeddedInactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ 0 (hc _).ne' (hc _).ne' le_rfl (π Y)
    exact hzero.trans hzero'.symm

section IndexedTensorCovariance

variable {S K : Type*} [CommSemiring S] [DecidableEq K]
  {U : K → Type*} [∀ i, AddCommMonoid (U i)] [∀ i, Module S (U i)]

private theorem indexedTensor_updateFactor_covariance (i₀ : K) (m : S) (q : ∀ i, Module.End S (U i))
    (d : Module.End S (U i₀)) (circleOperator : Module.End S (⨂[S] i, U i))
    (heq : ∀ v, d (q i₀ v) = m • q i₀ (d v))
    (hA : ∀ z : ∀ i, U i, circleOperator (PiTensorProduct.tprod S z) =
      PiTensorProduct.tprod S (Function.update z i₀ (d (z i₀)))) :
    circleOperator.comp (PiTensorProduct.map q) =
      m • (PiTensorProduct.map q).comp circleOperator := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  change circleOperator (PiTensorProduct.map _ (PiTensorProduct.tprod S a)) =
    m • PiTensorProduct.map _ (circleOperator (PiTensorProduct.tprod S a))
  have hupdate (y : U i₀) :
      (fun i ↦ q i (Function.update a i₀ y i)) =
        Function.update (fun i ↦ q i (a i)) i₀ (q i₀ y) := by
    funext i
    by_cases h : i = i₀
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  rw [PiTensorProduct.map_tprod, hA, hA, PiTensorProduct.map_tprod, hupdate,
    ← (PiTensorProduct.tprod S).map_update_smul _ i₀]
  congr 1
  funext i
  by_cases h : i = i₀
  · subst i
    simpa only [Function.update_self] using heq (a i₀)
  · simp only [Function.update_of_ne h]

private theorem indexedTensor_covariance_of_equiv {V : Type*} [AddCommMonoid V] [Module S V]
    (i₀ : K) (m : S) (F : V ≃ₗ[S] ⨂[S] i, U i)
    (d q : Module.End S V) (qᵢ : ∀ i, Module.End S (U i)) (d₀ : Module.End S (U i₀))
    (hpoint : ∀ v, F (q v) = PiTensorProduct.map qᵢ (F v))
    (hfactor : ∀ v, d₀ (qᵢ i₀ v) = m • qᵢ i₀ (d₀ v))
    (hdiff : ∀ z : ∀ i, U i, F (d (F.symm (PiTensorProduct.tprod S z))) =
      PiTensorProduct.tprod S (Function.update z i₀ (d₀ (z i₀)))) (v : V) :
    d (q v) = m • q (d v) := by
  let D := (F.conjAlgEquiv S) d
  have hD (v' : V) : D (F v') = F (d v') := by
    change F (d (F.symm (F v'))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hAB := indexedTensor_updateFactor_covariance i₀ m qᵢ d₀ D hfactor hdiff
  have h := DFunLike.congr_fun hAB (F v)
  change D (PiTensorProduct.map qᵢ (F v)) = m • PiTensorProduct.map qᵢ (D (F v)) at h
  rw [← hpoint v, hD, hD, ← hpoint] at h
  exact F.injective (by simpa only [map_smul] using h)

end IndexedTensorCovariance

/-- The discrete plane circle action transforms by the determinant of the compact point. -/
private theorem planeCircle_covariant_atPoint
    (k₁ : ℕ) (hk₁ : 0 < k₁) (p₁ : planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (v : planeDiscreteCarrier) :
    let U := planeDiscreteRationalModule k₁ hk₁
    let ρ := ClassicalFPP.RationalComodule.atPoint p₁ U.coaction
    let determinant := (planeOrthogonalGenericMatrix.map p₁).det
    U.action planeH (ρ v) = determinant • ρ (U.action planeH v) := by
  intro U ρ determinant
  have hH :
      ClassicalFPP.RationalComodule.atPoint p₁ planeRationalPair.adjoint planeH =
        determinant • planeH := by
    change LinearMap.tensorComponent p₁.toLinearMap (planeOrthogonalAdjoint.coact planeH) =
      (planeOrthogonalGenericMatrix.map p₁).det • planeH
    have hC := congrArg (fun z ↦ LinearMap.tensorComponent p₁.toLinearMap z) planeOrthogonalAdjoint_H
    exact hC.trans ((LinearMap.tensorComponent_tmul p₁.toLinearMap planeH
      planeOrthogonalGenericMatrix.det).trans
      (congrArg (fun a : ℂ ↦ a • planeH) (p₁.toRingHom.map_det planeOrthogonalGenericMatrix)))
  have hsquare : determinant * determinant = 1 := by
    change planeComplexDeterminant (WithConv.toConv p₁) *
      planeComplexDeterminant (WithConv.toConv p₁) = 1
    obtain ⟨z, hz | hz⟩ := planeOrthogonalPoint_diagonal_or_reflected p₁
    · have hP : WithConv.toConv p₁ = planeComplexDiagonalHom z :=
        WithConv.ofConv_injective hz
      have hone : planeComplexDeterminant (WithConv.toConv p₁) = 1 :=
        (congrArg (fun g ↦ planeComplexDeterminant g) hP).trans (planeComplexDeterminant_diagonal z)
      exact (congrArg₂ (· * ·) hone hone).trans (one_mul 1)
    · have hP : WithConv.toConv p₁ = planeComplexDiagonalHom z * planeComplexReflection :=
        WithConv.ofConv_injective hz
      have hnegative : planeComplexDeterminant (WithConv.toConv p₁) = -1 := by
        calc
          _ = planeComplexDeterminant (planeComplexDiagonalHom z * planeComplexReflection) :=
            congrArg (fun g ↦ planeComplexDeterminant g) hP
          _ = planeComplexDeterminant (planeComplexDiagonalHom z) *
              planeComplexDeterminant planeComplexReflection := map_mul _ _ _
          _ = -1 := (congrArg₂ (· * ·) (planeComplexDeterminant_diagonal z)
            planeComplexDeterminant_reflection).trans (one_mul _)
      exact (congrArg₂ (· * ·) hnegative hnegative).trans (by norm_num)
  have h := U.atPoint_action p₁ planeH v
  rw [hH, map_smul, LinearMap.smul_apply] at h
  change ρ (U.action planeH v) = determinant • U.action planeH (ρ v) at h
  rw [h, smul_smul, hsquare, one_smul]

include haxes haxℓ hsₚ hsₗ in
/-- The inducing factors other than the specified plane have zero action
of its signed compact Cartan element. -/
private theorem associatedPlaneWall_inactiveFactors_action_zero
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    ∀ i : Fin (R + j + b + 1), i ≠ ((p₀.castAdd j).castAdd b).castSucc →
      (lemma47SplitInducingFactors f c hc hi aNorm k hk H i).action (jₚ planeH.val) = 0 := by
  classical
  let X := jₚ planeH.val
  let T := lemma47SplitInducingFactors f c hc hi aNorm k hk H
  let i₀ := ((p₀.castAdd j).castAdd b).castSucc
  have hzero (d : ℝ) (hP : c (.inl p₀) ≠ d) (hℓ : c (.inr ℓ₀) ≠ d) (hd : 0 ≤ d) :
      lemma47SplitFibreLieHom x d X = 0 :=
    associatedPlaneWall_embeddedInactiveFibre e ε f c hc p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
      d hP hℓ hd planeH.val
  have hplane (i : Fin R) (hne : i ≠ p₀) :
      (lemma47SplitInducingPlane f c hc hi k hk i).action X = 0 := by
    have hp : c (.inl p₀) ≠ c (.inl i) := hi.ne (fun h ↦ hne (Sum.inl.inj h).symm)
    have hℓ : c (.inr ℓ₀) ≠ c (.inl i) := hi.ne Sum.inr_ne_inl
    have hz := hzero (c (.inl i)) hp hℓ (hc _).le
    have h :
        lemma47SplitDerivedPlaneProjection I₀ f c hc hi (.inl i) (Equiv.refl (Fin 2)) X = 0 := by
      change planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2)))
        ((Matrix.reindexAlgEquiv ℂ ℂ (lemma47PositiveSplitFibreEquiv I₀ f c hc hi (.inl i)).symm)
          (lemma47SplitFibreLieHom x (c (.inl i)) X))) = 0
      rw [hz, map_zero, map_zero, map_zero]
    exact (congrArg (planeDiscreteRationalModule (k i) (hk i)).action h).trans (map_zero _)
  have hline (i : Fin j ⊕ Fin b) :
      (lemma47SplitInducingLine f c hc hi aNorm i).action X = 0 := by
    apply LinearMap.ext
    intro v
    let χ := lemma47SplitLineParity I₀ f c hc hi (.inr i)
      (Sum.elim (fun _ ↦ aNorm) (fun _ ↦ aNorm - 1) i)
    have hv := pairCharacterTwist_action χ (Representations.trivialCoefficients (L x) (ModuleCat.of ℂ ℂ)) X v
    refine hv.trans ?_
    let W := (lemma47SplitInducingLine f c hc hi aNorm i).V
    change (0 : W) + (0 : ℂ) • v = (0 : W)
    exact (zero_add _).trans (zero_smul ℂ v)
  have hres :
      (lemma47SplitResidualModule I₀ f c hc hi (Equiv.refl (Fin m)) H).action X = 0 := by
    have h : lemma47SplitResidualLieProjection I₀ f c hc X = 0 := by
      apply Subtype.ext
      change (Matrix.reindexAlgEquiv ℂ ℂ (lemma47ZeroSplitFibreEquiv I₀ f c hc).symm)
        (lemma47SplitFibreLieHom x 0 X) = 0
      rw [hzero 0 (hc _).ne' (hc _).ne' le_rfl, map_zero]
    change H.action (lemma47SplitResidualOriginalLieProjection I₀ f c hc (Equiv.refl (Fin m)) X) = 0
    unfold lemma47SplitResidualOriginalLieProjection
    simp only [LieHom.comp_apply, h, map_zero]
  let ZeroAction (D : Representations (L x)) : Prop := D.action X = 0
  intro i hh
  change ZeroAction (T i)
  induction i using Fin.lastCases with
  | last =>
    dsimp only [T, lemma47SplitInducingFactors]
    rw [Fin.snoc_last]
    exact hres
  | cast i =>
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        have h : i ≠ p₀ := by
          intro he
          subst i
          exact hh rfl
        dsimp only [T, lemma47SplitInducingFactors]
        rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
        exact hplane i h
      | right i =>
        dsimp only [T, lemma47SplitInducingFactors]
        rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
        exact hline (.inl i)
    | right i =>
      dsimp only [T, lemma47SplitInducingFactors]
      rw [Fin.snoc_castSucc, Fin.append_right]
      exact hline (.inr i)

/-- The diagonal point of a plane acts trivially on every other inducing factor. -/
private theorem splitInducingFactor_planeProbe_trivial
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) (z : ℂˣ) :
    ∀ i : Fin (R + j + b + 1), i ≠ ((p₀.castAdd j).castAdd b).castSucc →
      ClassicalFPP.RationalComodule.atPoint (lemma47PlaneDiagonalProbe f c hc hi p₀ z)
        (lemma47SplitInducingFactors f c hc hi aNorm k hk H i).coaction = LinearMap.id := by
  classical
  let q := lemma47PlaneDiagonalProbe f c hc hi p₀ z
  let T := lemma47SplitInducingFactors f c hc hi aNorm k hk H
  let i₀ := ((p₀.castAdd j).castAdd b).castSucc
  let TrivialAt (D : Representations (L x)) : Prop :=
    ClassicalFPP.RationalComodule.atPoint q D.coaction = LinearMap.id
  intro i h
  change TrivialAt (T i)
  induction i using Fin.lastCases with
  | last =>
    dsimp only [T, lemma47SplitInducingFactors]
    rw [Fin.snoc_last]
    exact lemma47PlaneProbe_residual f c hc hi H p₀ z
  | cast i =>
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        have hi' : i ≠ p₀ := by rintro rfl; exact h rfl
        dsimp only [T, lemma47SplitInducingFactors]
        rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
        apply LinearMap.ext
        intro u
        change ClassicalFPP.RationalComodule.atPoint (lemma47PlaneDiagonalProbe f c hc hi p₀ z)
          (lemma47SplitInducingPlane f c hc hi k hk i).coaction u = u
        rw [lemma47PlaneProbe_factor f c hc hi k hk p₀ z i u, if_neg hi',
          planeOrthogonalDiagonalPoint_one]
        exact ClassicalFPP.RationalComodule.atPoint_convOne
          (planeDiscreteRationalCompact (k i) (hk i)) u
      | right i =>
        dsimp only [T, lemma47SplitInducingFactors]
        rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
        exact lemma47PlaneProbe_line f c hc hi aNorm p₀ z (.inl i)
    | right i =>
      dsimp only [T, lemma47SplitInducingFactors]
      rw [Fin.snoc_castSucc, Fin.append_right]
      exact lemma47PlaneProbe_line f c hc hi aNorm p₀ z (.inr i)

private theorem splitInducingPlane_covariant_atPoint
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (Y : l x)
    (hY : lemma47SplitDerivedPlaneProjection I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2)) Y =
      planeH)
    (g : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x) →ₐ[ℂ] ℂ) :
    let P := g.comp (lemma47SplitPlaneCoordinate I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2))).toAlgHom
    let determinant := (planeOrthogonalGenericMatrix.map P).det
    let D := lemma47SplitInducingPlane f c hc hi k hk p₀
    ∀ v : D.V, D.action Y (ClassicalFPP.RationalComodule.atPoint g D.coaction v) =
      determinant • ClassicalFPP.RationalComodule.atPoint g D.coaction (D.action Y v) := by
  intro P determinant D v
  let U := planeDiscreteRationalModule (k p₀) (hk p₀)
  have hp (v' : planeDiscreteCarrier) :
      ClassicalFPP.RationalComodule.atPoint g D.coaction v' =
        ClassicalFPP.RationalComodule.atPoint P U.coaction v' :=
    lemma47SplitDiscretePlaneModule_atPoint (Z := Fin m) (J := J₀) I₀ f c hc hi (.inl p₀)
      (Equiv.refl (Fin 2)) (k p₀) (hk p₀) g v'
  let Yp := lemma47SplitDerivedPlaneProjection I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2)) Y
  let point := ClassicalFPP.RationalComodule.atPoint P U.coaction
  have hleft :
      D.action Y (ClassicalFPP.RationalComodule.atPoint g D.coaction v) =
        D.action Y (point v) :=
    congrArg (fun z : D.V ↦ D.action Y z) (hp v)
  have hmiddle :
      D.action Y (point v) = determinant • (point (D.action Y v) : D.V) := by
    change U.action Yp (point v) = determinant • point (U.action Yp v)
    rw [show Yp = planeH from hY]
    exact planeCircle_covariant_atPoint (k p₀) (hk p₀) P v
  have hright :
      determinant • (point (D.action Y v) : D.V) =
        determinant • ClassicalFPP.RationalComodule.atPoint g D.coaction (D.action Y v) :=
    congrArg (fun z : D.V ↦ determinant • z) (hp (D.action Y v)).symm
  exact hleft.trans (hmiddle.trans hright)

set_option maxHeartbeats 1600000 in
include haxes haxℓ hsₚ hsₗ in
/-- On the original full inducing coefficient the signed active circle
has exactly the same possible small weights as the discrete plane. -/
theorem lemma47AssociatedPlaneWall_circle
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    let Z := lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
    let a := (Z.action.comp jₚ).comp planeLie.incl
    letI := LieRingModule.compLieHom Z.V a
    letI := LieModule.compLieHom Z.V a
    PlaneFibreSmallWeights (D := Z.V) (k p₀) ∧
      (∀ (z : ℂˣ) (j : ℤ) (u : Z.V), ⁅planeH,u⁆ = (j : ℂ) • u →
        ClassicalFPP.RationalComodule.atPoint (lemma47PlaneDiagonalProbe f c hc hi p₀ z)
          Z.coaction u = ((z ^ j : ℂˣ) : ℂ) • u) ∧
      ∀ (g : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x) →ₐ[ℂ] ℂ) (u : Z.V),
        ⁅planeH,ClassicalFPP.RationalComodule.atPoint g Z.coaction u⁆ =
          (planeOrthogonalGenericMatrix.map
            (g.comp (lemma47SplitPlaneCoordinate I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2))).toAlgHom)).det •
            ClassicalFPP.RationalComodule.atPoint g Z.coaction ⁅planeH,u⁆ := by
  classical
  intro Z circleAction
  letI : LieRingModule planeLie Z.V := LieRingModule.compLieHom Z.V circleAction
  letI : LieModule ℂ planeLie Z.V := LieModule.compLieHom Z.V circleAction
  let X := jₚ planeH.val
  let T := lemma47SplitInducingFactors f c hc hi aNorm k hk H
  let i₀ := ((p₀.castAdd j).castAdd b).castSucc
  let plane := lemma47SplitInducingPlane f c hc hi k hk p₀
  have hT : T i₀ = plane := by simp [T, i₀, plane, lemma47SplitInducingFactors]
  let coordinate (D : Representations (L x)) (h : D = plane) : D.V ≃ₗ[ℂ] planeDiscreteCarrier := by
    subst D
    exact LinearEquiv.refl ℂ planeDiscreteCarrier
  let E := coordinate (T i₀) hT
  have hQ : lemma47SplitDerivedPlaneProjection I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2)) X =
      planeH := by
    change lemma47SplitDerivedPlaneProjection I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2))
      (jₚ planeH.val) = planeH
    rw [associatedPlaneWall_embeddedDerived e ε f c hc hi p₀ sₚ haxes hsₚ,
      planeTracelessProjection_val, planeInverseTransposeLieEquiv_H]
    split <;> rfl
  have hE' (D : Representations (L x)) (h : D = plane) (v : D.V) :
      coordinate D h (D.action X v) = planeDiscreteH (k p₀) (coordinate D h v) := by
    subst D
    change (planeDiscreteRationalModule (k p₀) (hk p₀)).action
      (lemma47SplitDerivedPlaneProjection I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2)) X) v =
      planeDiscreteH (k p₀) v
    rw [hQ]
    exact LinearMap.congr_fun (planeDiscreteLieAction_H (k p₀)) v
  have hE (v : (T i₀).V) : E ((T i₀).action X v) = planeDiscreteH (k p₀) (E v) :=
    hE' (T i₀) hT v
  have han (i : Fin (R + j + b + 1)) (hh : i ≠ i₀) : (T i).action X = 0 :=
    associatedPlaneWall_inactiveFactors_action_zero e ε f c hc hi p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ aNorm k hk H i hh
  obtain ⟨F, hpoint, hF⟩ := lemma47SplitInducingCoefficient_indexedCoordinates f c hc hi aNorm k hk H
  have hLie (v : ∀ i, (T i).V) :
      F (⁅planeH, F.symm (PiTensorProduct.tprod ℂ v)⁆) =
        PiTensorProduct.tprod ℂ
          (Function.update v i₀ (E.symm (planeDiscreteH (k p₀) (E (v i₀))))) := by
    change F (Z.action X (F.symm (PiTensorProduct.tprod ℂ v))) = _
    rw [hF, LinearEquiv.apply_symm_apply, piTensorProductDifferential_tprod]
    rw [Finset.sum_eq_single i₀]
    · have hi : (T i₀).action X (v i₀) = E.symm (planeDiscreteH (k p₀) (E (v i₀))) := by
        apply E.injective
        rw [hE, LinearEquiv.apply_symm_apply]
      exact congrArg (fun y ↦ PiTensorProduct.tprod ℂ (Function.update v i₀ y)) hi
    · intro i _ hi
      change PiTensorProduct.tprod ℂ (Function.update v i ((T i).action X (v i))) = 0
      rw [han i hi, LinearMap.zero_apply]
      exact (PiTensorProduct.tprod ℂ).map_coord_zero i (Function.update_self i 0 v)
    · simp
  refine ⟨planeFibreSmallWeights_of_indexedTensor _ _ i₀ F E hLie,?_,?_⟩
  · intro z
    let q := lemma47PlaneDiagonalProbe f c hc hi p₀ z
    apply planeFibre_point_of_indexedTensor_eigen _ (k p₀) (hk p₀) i₀ z F E hLie
      (ClassicalFPP.RationalComodule.atPoint q Z.coaction)
    intro v
    rw [hpoint,LinearEquiv.apply_symm_apply,PiTensorProduct.map_tprod]
    have hEPoint' (D : Representations (L x)) (h : D = plane) (u : D.V) :
        ClassicalFPP.RationalComodule.atPoint q D.coaction u =
          (coordinate D h).symm (ClassicalFPP.RationalComodule.atPoint (planeOrthogonalDiagonalPoint z)
            (planeDiscreteRationalCompact (k p₀) (hk p₀)) (coordinate D h u)) := by
      subst D
      change ClassicalFPP.RationalComodule.atPoint q plane.coaction u =
        ClassicalFPP.RationalComodule.atPoint (planeOrthogonalDiagonalPoint z)
          (planeDiscreteRationalCompact (k p₀) (hk p₀)) u
      simpa only [q, plane, if_pos rfl, if_true] using lemma47PlaneProbe_factor f c hc hi k hk p₀ z p₀ u
    have hSpectator (i : Fin (R + j + b + 1)) (h : i ≠ i₀) :
        ClassicalFPP.RationalComodule.atPoint q (T i).coaction = LinearMap.id :=
      splitInducingFactor_planeProbe_trivial f c hc hi p₀ aNorm k hk H z i h
    congr 1
    funext i
    by_cases h : i = i₀
    · subst i
      rw [Function.update_self]
      exact hEPoint' (T i₀) hT (v i₀)
    · rw [Function.update_of_ne h]
      exact DFunLike.congr_fun (hSpectator i h) (v i)
  · intro g u
    let ρ := ClassicalFPP.RationalComodule.atPoint g Z.coaction
    let P := g.comp (lemma47SplitPlaneCoordinate I₀ f c hc hi (.inl p₀) (Equiv.refl (Fin 2))).toAlgHom
    let m := (planeOrthogonalGenericMatrix.map P).det
    have heq' (D : Representations (L x)) (h : D = plane) (v : D.V) :
        D.action X (ClassicalFPP.RationalComodule.atPoint g D.coaction v) =
          m • ClassicalFPP.RationalComodule.atPoint g D.coaction (D.action X v) := by
      subst D
      exact splitInducingPlane_covariant_atPoint f c hc hi p₀ k hk X hQ g v
    have hA (z : ∀ i, (T i).V) :
        F (⁅planeH, F.symm (PiTensorProduct.tprod ℂ z)⁆) =
          PiTensorProduct.tprod ℂ (Function.update z i₀ ((T i₀).action X (z i₀))) := by
      exact (hLie z).trans (congrArg
        (fun y : (T i₀).V ↦ PiTensorProduct.tprod ℂ (Function.update z i₀ y))
        (E.symm_apply_eq.mpr (hE (z i₀)).symm))
    change Z.action X (ρ u) = m • ρ (Z.action X u)
    exact indexedTensor_covariance_of_equiv i₀ m F (Z.action X) ρ
      (fun i ↦ ClassicalFPP.RationalComodule.atPoint g (T i).coaction)
      ((T i₀).action X) (hpoint g) (heq' (T i₀) hT) hA u


include haxes haxℓ hsₚ hsₗ in
theorem lemma47AssociatedPlaneWall_smallWeights
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    let Z := lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
    let a := (Z.action.comp jₚ).comp planeLie.incl
    letI := LieRingModule.compLieHom Z.V a
    letI := LieModule.compLieHom Z.V a
    PlaneFibreSmallWeights (D := Z.V) (k p₀) :=
  (lemma47AssociatedPlaneWall_circle e ε f c hc hi p₀ ℓ₀ sₚ sₗ haxes haxℓ hsₚ hsₗ
    aNorm k hk H).1

end ClassicalFPP.SectionFour
