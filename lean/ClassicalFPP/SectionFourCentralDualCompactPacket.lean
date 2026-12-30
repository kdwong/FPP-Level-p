import AlgebraicFPP.Symplectic.CoordinateEquivCoaction
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralDualFinePair
import ClassicalFPP.SectionFourGradedCompactRho
import ClassicalFPP.SectionFourOriginalLocalReversalLowest
import ClassicalFPP.SectionFourPairCoordinateHarishChandra
import ClassicalFPP.CompactChamberHalfSum

/-! The compact packet of the transported fine inducing module. -/

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Matrix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

section PacketTransport

variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

/-- A comparison of shifted norms in both chambers preserves minimality
when occurring highest types are carried in both directions. -/
private theorem lowest_of_weight_transport
    (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)
    (X : Representations.{0} Q₁.leviPair) (Y : Representations.{0} Q₂.leviPair)
    (w : C₁.Weight → C₁.Weight) (hw : ∀ ξ, w (w ξ) = ξ)
    (f : LeviCompactType B₁ → LeviCompactType B₂)
    (g : LeviCompactType B₂ → LeviCompactType B₁)
    (hf : ∀ τ : LeviCompactType B₁, τ.Occurs X.coaction → (f τ).Occurs Y.coaction)
    (hg : ∀ σ : LeviCompactType B₂, σ.Occurs Y.coaction → (g σ).Occurs X.coaction)
    (hf' : ∀ τ ξ, C₁.IsLeviHighestWeight τ ξ → C₂.IsLeviHighestWeight (f τ) (w ξ))
    (hg' : ∀ σ ζ, C₂.IsLeviHighestWeight σ ζ → C₁.IsLeviHighestWeight (g σ) (w ζ))
    (hnorm : ∀ ξ : C₁.Weight,
      D.weightForm (w ξ + 2 • C₂.leviRhoCompact) (w ξ + 2 • C₂.leviRhoCompact) =
        D.weightForm (ξ + 2 • C₁.leviRhoCompact) (ξ + 2 • C₁.leviRhoCompact))
    (τ : LeviCompactType B₁) (ξ : C₁.Weight) (h : C₁.IsLeviLowest X τ ξ) :
    C₂.IsLeviLowest Y (f τ) (w ξ) := by
  refine ⟨hf τ h.1, hf' τ ξ h.2.1, ?_⟩
  intro σ ζ hσ hζ
  have he := hnorm (w ζ)
  rw [hw ζ] at he
  exact (hnorm ξ).le.trans
    ((h.2.2 (g σ) (w ζ) (hg σ hσ) (hg' σ ζ hζ)).trans he.ge)

private theorem packet_of_lowest_shift
    (C : BottomLayerCartan D Q₁) (Y : Representations.{0} Q₁.leviPair)
    (hY : Y.IsHarishChandra ∧ Y.IsIrreducible)
    (τ : LeviCompactType B₁) (ξ μ Λ : C.Weight) (hτ : C.IsLeviLowest Y τ ξ)
    (hΛ : C.IsLambdaA μ Λ) (hQ : C.ContainsLambdaAParabolic Λ)
    (hs : μ = ξ + C.noncompactShift) :
    InLeviAdmissiblePacket C (Λ - Q₁.rhoU.comp C.includeCompact) Y :=
  ⟨hY.1, hY.2, τ, ξ, hτ, C.isLeviLambdaA_of_weightShift μ ξ Λ hΛ hQ hs⟩

end PacketTransport

variable (r : ℕ)
local notation "P" => originalSymplecticCartanPair r
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "D" => originalNativeCompactWeightData r
local notation "ω" => originalNativeCompactWeight r
local notation "ψ" => originalNativeCompactWeightCoordinates r

private local instance : IsKilling ℝ g₀ := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

section CompactTransport

variable {d d' : Fin r → ℝ}
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d
local notation "B'" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d'

@[instance_reducible] private def fineLeviTypeTransport (f : B ≃ₐc[ℂ] B') (τ : LeviCompactType B) :
    LeviCompactType B' :=
  let κ := corestrictCompactType f.toBialgHom.toCoalgHom f.injective
    (⟨τ.dim, τ.action, τ.simple⟩ : CompactType (compactLeviCoordinateAlgebra r d))
  ⟨τ.dim, corestrictRationalComodule f.toBialgHom.toCoalgHom τ.action, κ.simple⟩

private theorem fineLeviTypeTransport_occurs
    (f : B ≃ₐc[ℂ] B') (τ : LeviCompactType B)
    {W : Type} [AddCommGroup W] [Module ℂ W] (a : TauCeti.Comodule ℂ B W) :
    (fineLeviTypeTransport r f τ).Occurs
      (corestrictRationalComodule f.toBialgHom.toCoalgHom a) ↔ τ.Occurs a :=
  compactType_occurs_corestrict_iff f.toBialgHom.toCoalgHom f.injective
    (⟨τ.dim, τ.action, τ.simple⟩ : CompactType (compactLeviCoordinateAlgebra r d)) a

private theorem fineLeviTypeTransport_occurs_inverse
    (f : B ≃ₐc[ℂ] B') (σ : LeviCompactType B')
    {W : Type} [AddCommGroup W] [Module ℂ W] (a : TauCeti.Comodule ℂ B W)
    (hσ : σ.Occurs (corestrictRationalComodule f.toBialgHom.toCoalgHom a)) :
    (fineLeviTypeTransport r f.symm σ).Occurs a := by
  have h := (fineLeviTypeTransport_occurs r f.symm σ
    (corestrictRationalComodule f.toBialgHom.toCoalgHom a)).mpr hσ
  exact Eq.mp (congrArg (fun b ↦ (fineLeviTypeTransport r f.symm σ).Occurs b)
    (corestrictRationalComodule_equiv_cancel f a)) h

private theorem fineTangent_cancel {A A' : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing A'] [HopfAlgebra ℂ A']
    (f : A ≃ₐc[ℂ] A') (Y : AlgebraicGroupLieAlgebra ℂ A) :
    coordinateTangentMap f.toBialgHom (coordinateTangentMap f.symm.toBialgHom Y) = Y := by
  have he : f.symm.toBialgHom.comp f.toBialgHom = BialgHom.id ℂ A :=
    DFunLike.ext _ _ f.symm_apply_apply
  have h := coordinateTangentMap_comp f.toBialgHom f.symm.toBialgHom
  rw [he, coordinateTangentMap_id] at h
  exact LieHom.congr_fun h.symm Y

end CompactTransport

private def orderedDualMatrix (X : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := Matrix.of (fun i j ↦ -X j.rev i.rev)

private theorem orderedDualMatrix_twice (X : Matrix (Fin r) (Fin r) ℂ) :
    orderedDualMatrix r (orderedDualMatrix r X) = X := by
  ext i j
  simp [orderedDualMatrix]

private theorem orderedDualMatrix_diagonal (a : Fin r → ℂ) :
    orderedDualMatrix r (Matrix.diagonal a) = Matrix.diagonal (fun i ↦ -a i.rev) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [orderedDualMatrix]
  · have h' : j.rev ≠ i.rev := fun e ↦ h (Fin.rev_injective e.symm)
    simp [orderedDualMatrix, Matrix.diagonal_apply_ne, h, h']

private theorem orderedDualMatrix_upper {X : Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i j, j ≤ i → X i j = 0) :
    ∀ i j, j ≤ i → orderedDualMatrix r X i j = 0 := by
  intro i j hij
  change -X j.rev i.rev = 0
  rw [h _ _ (Fin.rev_le_rev.mpr hij), neg_zero]

-- The same vector satisfies the two matrix equations after transport.
private theorem fineNativeVector_transport
    {d d' : Fin r → ℝ}
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d'))
    (hf : ∀ Y, originalLeviNativeTangentMatrix r d (coordinateTangentMap f.toBialgHom Y) =
      orderedDualMatrix r (originalLeviNativeTangentMatrix r d' Y))
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (δ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d) U)
    (α : Fin r → ℂ) (v : U) (hv : OriginalNativeMatrixHighestVector d δ α v) :
    OriginalNativeMatrixHighestVector d'
      (corestrictRationalComodule f.toBialgHom.toCoalgHom δ) (fun i ↦ -α i.rev) v := by
  refine ⟨hv.1, ?_, ?_⟩
  · intro Y a ha
    have hY := hf Y
    rw [ha, orderedDualMatrix_diagonal] at hY
    refine (transportedRationalCoaction_tangent δ f.toBialgHom Y v).trans
      ((hv.2.1 _ _ hY).trans ?_)
    apply congrArg (fun t : ℂ ↦ t • v)
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i ↦ by
      simp only [Fin.revPerm_apply, Fin.rev_rev, mul_neg, neg_mul])
  · intro Y hY
    refine (transportedRationalCoaction_tangent δ f.toBialgHom Y v).trans (hv.2.2 _ ?_)
    rw [hf Y]
    exact orderedDualMatrix_upper r hY

section Fine

variable (μ : Fin r → ℤ) (hμ : Antitone μ)
local notation "η" => dualWeight μ
local notation "hη" => dualWeight_antitone μ hμ
local notation "c" => signedContent μ
local notation "c'" => signedContent η
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c
local notation "B'" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c'
local notation "E" => centralDualFineCoordinate r μ
local notation "T" => centralDualOrderedLie r
local notation "m" => originalLeviNativeTangentMatrix r c
local notation "m'" => originalLeviNativeTangentMatrix r c'
local notation "w" => centralDualCompactWeight r

private theorem fineDualTangent_matrix (Y : AlgebraicGroupLieAlgebra ℂ B') :
    m (coordinateTangentMap (E).toBialgHom Y) = orderedDualMatrix r (m' Y) := by
  let X := originalLeviCompactTangent r c' Y
  let Z := originalLeviCompactTangent r c (coordinateTangentMap (E).toBialgHom Y)
  have hX := originalLeviCompactTangent_inclusion r c' Y
  have hZ := originalLeviCompactTangent_inclusion r c (coordinateTangentMap (E).toBialgHom Y)
  have he : Z.val = T X.val :=
    hZ.symm.trans ((centralDualFineAmbient_inclusion r μ Y).symm.trans (congrArg T hX))
  rw [originalLeviNativeTangentMatrix_of_compact r c _ Z hZ,
    originalLeviNativeTangentMatrix_of_compact r c' _ X hX]
  exact centralDualOrdered_compact_matrix r X Z he

private theorem fineDualTangent_matrix_inv (Y : AlgebraicGroupLieAlgebra ℂ B) :
    m' (coordinateTangentMap (E).symm.toBialgHom Y) = orderedDualMatrix r (m Y) := by
  have h := fineDualTangent_matrix r μ (coordinateTangentMap (E).symm.toBialgHom Y)
  have he := (congrArg (m) (fineTangent_cancel (E) Y)).symm.trans h
  exact ((congrArg (orderedDualMatrix r) he).trans (orderedDualMatrix_twice r _)).symm

variable (hc : signedContent μ ≠ 0) (hc' : signedContent (dualWeight μ) ≠ 0)
local notation "Q" => originalContentParabolic r μ hμ hc
local notation "Q'" => originalContentParabolic r η hη hc'
local notation "C" => originalContentBottomLayerCartan r μ hμ hc
local notation "C'" => originalContentBottomLayerCartan r η hη hc'

/-- Transport the highest-vector condition before specializing either Cartan. -/
private theorem fineType_hasVector {d d' : Fin r → ℝ}
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d'))
    (hf : ∀ Y, originalLeviNativeTangentMatrix r d (coordinateTangentMap f.toBialgHom Y) =
      orderedDualMatrix r (originalLeviNativeTangentMatrix r d' Y))
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d))
    (α β : Fin r → ℂ) (hb : β = fun i ↦ -α i.rev)
    (hτ : ∃ v, OriginalNativeMatrixHighestVector d τ.action α v) :
    ∃ v, OriginalNativeMatrixHighestVector d' (fineLeviTypeTransport r f τ).action β v := by
  subst β
  obtain ⟨v, hv⟩ := hτ
  unfold fineLeviTypeTransport
  exact ⟨v, fineNativeVector_transport r f hf τ.action α v hv⟩

private theorem fineLeviHighest_of_vector
    {ν : Fin r → ℤ} (hν : Antitone ν) (h₁ : signedContent ν ≠ 0)
    (C₁ : BottomLayerCartan D (originalContentParabolic r ν hν h₁))
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν)))
    (ξ : C₁.Weight)
    (hτ : ∃ v, OriginalNativeMatrixHighestVector (signedContent ν) τ.action (ψ ξ) v) :
    C₁.IsLeviHighestWeight τ ξ := by
  obtain ⟨v, hv⟩ := hτ
  exact originalContentCartan_highest_of_native_matrix r ν hν h₁ C₁ τ ξ v hv.1 hv.2.1 hv.2.2

private theorem fineLeviHighest_transport
    {ν ν' : Fin r → ℤ} (hν : Antitone ν) (hν' : Antitone ν')
    (h₁ : signedContent ν ≠ 0) (h₂ : signedContent ν' ≠ 0)
    (C₁ : BottomLayerCartan D (originalContentParabolic r ν hν h₁))
    (C₂ : BottomLayerCartan D (originalContentParabolic r ν' hν' h₂))
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν)) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν')))
    (hf : ∀ Y, originalLeviNativeTangentMatrix r (signedContent ν)
      (coordinateTangentMap f.toBialgHom Y) =
        orderedDualMatrix r (originalLeviNativeTangentMatrix r (signedContent ν') Y))
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν)))
    (ξ : C₁.Weight) (h : C₁.IsLeviHighestWeight τ ξ) :
    C₂.IsLeviHighestWeight (fineLeviTypeTransport r f τ) (w ξ) := by
  have hτ := originalContentCartan_native_matrix_of_highest r ν hν h₁ C₁ τ ξ h
  have hτ' := fineType_hasVector r f hf τ (ψ ξ) (ψ (w ξ))
    (centralDualCompactWeight_coordinates r ξ) hτ
  exact fineLeviHighest_of_vector r hν' h₂ C₂ (fineLeviTypeTransport r f τ) (w ξ) hτ'

private theorem fineDualWeight_twice (ξ : Module.Dual ℂ (originalNativeCompactCartan r)) :
    w (w ξ) = ξ := by
  apply originalNativeCompactWeightCoordinates_injective
  rw [centralDualCompactWeight_coordinates]
  funext i
  simp only [centralDualCompactWeight_coordinates, Fin.rev_rev, neg_neg]

private theorem fineDualCompactRhoRow (i : Fin r) :
    compactLeviRhoRow c' i = -compactLeviRhoRow c i.rev := by
  classical
  unfold compactLeviRhoRow
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv Fin.revPerm
  intro j
  simp only [dualWeight_signedContent, neg_inj, Fin.revPerm_apply, Fin.rev_lt_rev, neg_sub, eq_comm]

private theorem fineDualCompactNorm (ξ : Module.Dual ℂ (originalNativeCompactCartan r)) :
    (D).weightForm (w ξ + 2 • (C').leviRhoCompact) (w ξ + 2 • (C').leviRhoCompact) =
      (D).weightForm (ξ + 2 • (C).leviRhoCompact) (ξ + 2 • (C).leviRhoCompact) := by
  refine (originalAdaptedCartan_compactLeviShiftedNorm r η hη c' hc'
    (originalContentGrading_adapted r η hη) C' (w ξ)).trans
      (Eq.trans ?_ (originalAdaptedCartan_compactLeviShiftedNorm r μ hμ c hc
        (originalContentGrading_adapted r μ hμ) C ξ).symm)
  unfold compactLeviShiftedNorm
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp only [Fin.revPerm_apply, centralDualCompactWeight_coordinates, fineDualCompactRhoRow,
    ← neg_add, star_neg, neg_mul_neg]

private theorem fineDualNoncompactShift_coordinates (i : Fin r) :
    ψ (C').noncompactShift i = -ψ (C).noncompactShift i.rev := by
  rw [originalContent_noncompactShift_coordinates r η hη hc' C',
    originalContent_noncompactShift_coordinates r μ hμ hc C]
  have hsign (x : ℝ) : gradingSign (-x) = -gradingSign x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [gradingSign_of_neg hx, gradingSign_of_pos (neg_pos.mpr hx), neg_neg]
    · simp [gradingSign]
    · rw [gradingSign_of_pos hx, gradingSign_of_neg (neg_neg_of_pos hx)]
  have hsum : (∑ j, gradingSign (c' i + c' j)) = -∑ j, gradingSign (c i.rev + c j) := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv Fin.revPerm
    intro j
    simp only [Fin.revPerm_apply, dualWeight_signedContent, ← neg_add, hsign]
  unfold symplecticRadicalWeightCoefficient
  rw [hsum, dualWeight_signedContent, hsign, ← neg_add, Int.cast_neg]

private theorem fineDual_weightShift (ξ : (C).Weight)
    (hξ : ω (fun i ↦ (μ i : ℂ)) = ξ + (C).noncompactShift) :
    ω (fun i ↦ (η i : ℂ)) = (show (C').Weight from w ξ) + (C').noncompactShift := by
  apply originalNativeCompactWeightCoordinates_injective
  funext i
  have h := congrFun (congrArg (originalNativeCompactWeightCoordinates r) hξ) i.rev
  simp only [map_add, Pi.add_apply, originalNativeCompactWeight_coordinates] at h ⊢
  rw [centralDualCompactWeight_coordinates, fineDualNoncompactShift_coordinates r μ hμ hc hc']
  simpa only [dualWeight, Int.cast_neg, neg_add] using congrArg Neg.neg h

section CoordinateEquivalence

variable {A A' 𝔩 𝔩' : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing A'] [HopfAlgebra ℝ A']
  [LieRing 𝔩] [LieAlgebra ℂ 𝔩] [LieRing 𝔩'] [LieAlgebra ℂ 𝔩']
  (R : GKCoordinates (ℂ ⊗[ℝ] A) 𝔩) [R.Presentation] (R' : GKCoordinates (ℂ ⊗[ℝ] A') 𝔩') [R'.Presentation]

private def PreservesLeviTypes
    (φ : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] A'))
    (F : Representations.{0} R ≌ Representations.{0} R') : Prop :=
  ∀ X : Representations.{0} R,
    (X.IsHarishChandra → X.IsIrreducible →
      (F.functor.obj X).IsHarishChandra ∧ (F.functor.obj X).IsIrreducible) ∧
    ∀ σ : LeviCompactType (ℂ ⊗[ℝ] A'), σ.Occurs (F.functor.obj X).coaction ↔
      σ.Occurs (corestrictRationalComodule φ.toBialgHom.toCoalgHom X.coaction)

private theorem coordinateEquivalence_preservesLeviTypes
    (hA' : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A'))
    (φ : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] A')) (j : 𝔩' ≃ₗ⁅ℂ⁆ 𝔩)
    (hinc : ∀ t, j (R'.inclusion t) = R.inclusion (coordinateTangentMap φ.toBialgHom t))
    (hadj : ∀ (p : (ℂ ⊗[ℝ] A') →ₐ[ℂ] ℂ) (x : 𝔩'),
      j (atPoint p R'.adjoint x) = atPoint (p.comp φ.toAlgEquiv.toAlgHom) R.adjoint (j x)) :
    PreservesLeviTypes R R' φ (pairCoordinateEquivalenceOfIso R R' hA' φ j hinc hadj) := by
  intro X
  refine ⟨fun hX hi ↦ ⟨?_, ?_⟩, ?_⟩
  · exact pairCoordinateTransport_harishChandra R R' φ j hinc hadj hA' X hX
  · exact pairCoordinateTransport_irreducible R R' φ.toBialgHom j.toLieHom
      hinc hadj hA' X hi φ.injective j.surjective
  · intro σ
    exact iff_of_eq (congrArg (fun (dc : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') X.V) ↦ σ.Occurs dc)
      (pairCoordinateEquivalenceOfIso_coaction R R' hA' φ j hinc hadj X))

end CoordinateEquivalence

private theorem fineDual_transport :
    PreservesLeviTypes (originalGradedLeviPair r c) (originalGradedLeviPair r c')
      E (centralDualFineLeviEquivalence r μ) := by
  simp only [centralDualFineLeviEquivalence, coordinateEquivalence_preservesLeviTypes]

private theorem fineDual_lowest
    (X : Representations.{0} (originalGradedLeviPair r c))
    (M : Representations.{0} (originalGradedLeviPair r c'))
    (hM : ∀ σ : LeviCompactType B', σ.Occurs M.coaction ↔
      σ.Occurs (corestrictRationalComodule (E).toBialgHom.toCoalgHom X.coaction))
    (τ : LeviCompactType B) (ξ : (C).Weight) (hX : (C).IsLeviLowest X τ ξ) :
    (C').IsLeviLowest M (fineLeviTypeTransport r E τ) (w ξ) :=
  lowest_of_weight_transport C C' X M w (fineDualWeight_twice r)
    (fineLeviTypeTransport r E) (fineLeviTypeTransport r (E).symm)
    (fun σ hσ ↦ (hM _).mpr ((fineLeviTypeTransport_occurs r E σ X.coaction).mpr hσ))
    (fun σ hσ ↦ fineLeviTypeTransport_occurs_inverse r E σ X.coaction ((hM σ).mp hσ))
    (fineLeviHighest_transport r hμ hη hc hc' C C' E (fineDualTangent_matrix r μ))
    (fineLeviHighest_transport r hη hμ hc' hc C' C (E).symm (fineDualTangent_matrix_inv r μ))
    (fineDualCompactNorm r μ hμ hc hc') τ ξ hX

/-- Transport of the packet condition uses the actual Levi type and
the original compact lowest-weight criterion in both directions. -/
theorem centralDualFine_compactPacket

    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (Z : ABPTV.CorrespondingLeviDatum C Y (ω (fun i ↦ (μ i : ℂ)))
      (ω (fun i ↦ (c i : ℂ)))) :
    let M := (centralDualFineLeviEquivalence r μ).functor.obj Z.inducing
    let Λ : (C').Weight := ω (fun i ↦ (c' i : ℂ))
    InLeviAdmissiblePacket C' (Λ - (Q').rhoU.comp (C').includeCompact) M := by
  intro M Λ
  let ξ := Z.lowestWeight
  let τ := Z.lowestType
  have hM := fineDual_transport r μ Z.inducing
  exact packet_of_lowest_shift C' M
    (hM.1 Z.harishChandra Z.irreducible)
    (fineLeviTypeTransport r E τ) (w ξ) (ω (fun i ↦ (η i : ℂ))) Λ
    (fineDual_lowest r μ hμ hc hc' Z.inducing M hM.2 τ ξ Z.lowest)
    (originalContentBottomCartan_isLambdaA r η hη hc')
    (originalContentBottomCartan_contains r η hη hc')
    (fineDual_weightShift r μ hμ hc hc' ξ Z.weight_shift)

end Fine

end ClassicalFPP.SectionFour
