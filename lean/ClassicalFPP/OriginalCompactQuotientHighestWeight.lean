import ClassicalFPP.OriginalCompactTypeCoinvariants

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  ((OT).action.toLinearMap.comp (Q.compactOppositeNilradical).incl.toLinearMap)

/-- Every nonzero vector of maximal grading survives the actual canonical
compact nilradical projection. Neither irreducibility nor a form is assumed. -/
theorem compactType_nilradicalProjection_ne_zero_of_maximal
    (z : ℂ) (hdiag : (⨆ t : ℂ, (T.action Q.compactGradingElement).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (T.action Q.compactGradingElement).eigenspace t = ⊥)
    (v : T.V) (hv : v ≠ 0) (hHv : T.action Q.compactGradingElement v = z • v) :
    (RT).mkQ v ≠ 0 := by
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  have hn : (Q.oppositeRadical.comap P.k.incl).toSubmodule ≤
      ⨆ w : {w : ℂ // w.re < 0}, Q.compactGradingAction.eigenspace (- -w.1) := by
    change Q.compactOppositeRadicalSubspace ≤ _
    rw [Q.compactOppositeRadicalSubspace_eq_gradingPart]
    refine iSup₂_le fun w hw ↦ le_iSup_of_le (⟨w, hw⟩ : {w : ℂ // w.re < 0}) ?_
    simp only [neg_neg]
    exact le_rfl
  have hR := negative_actionCoinvariantRelations_le_lower
    (Q.oppositeRadical.comap P.k.incl) Q.compactGradingElement
    (fun w : {w : ℂ // w.re < 0} ↦ -w.1)
    (fun w ↦ by simpa only [Complex.neg_re] using neg_pos.mpr w.property)
    hn z hdiag hmax
  change actionCoinvariantRelations
    (T.action.toLinearMap.comp (Q.oppositeRadical.comap P.k.incl).incl.toLinearMap) ≤
      ⨆ t ∈ {t : ℂ | t.re < z.re}, (T.action Q.compactGradingElement).eigenspace t at hR
  rw [← Q.compactType_nilradicalRelations_eq hC hB T] at hR
  have hd : Disjoint ((T.action Q.compactGradingElement).eigenspace z)
      (⨆ t ∈ {t : ℂ | t.re < z.re}, (T.action Q.compactGradingElement).eigenspace t) :=
    (T.action Q.compactGradingElement).eigenspaces_iSupIndep.disjoint_biSup (by simp)
  intro he
  have hmem : v ∈ (RT).mkQ.ker := he
  rw [Submodule.ker_mkQ] at hmem
  exact hv (Submodule.disjoint_def.mp (hd.mono_right hR) v
    (Module.End.mem_eigenspace_iff.mpr hHv) hmem)

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.BottomLayerCartan

universe u v
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {W : Type v} [AddCommGroup W] [Module ℂ W]

/-- The prescribed Levi highest-vector condition on an arbitrary rational
representation, with the same Cartan and positive tangent directions as
`IsLeviHighestWeight` for compact types. -/
def HasLeviHighestWeight (d : TauCeti.Comodule ℂ B W) (ξ : C.Weight) : Prop :=
  letI := d
  ∃ w : W, w ≠ 0 ∧
    (∀ H : D.h, lieAction (B := B) W (C.tangent H) w = ξ H • w) ∧
    ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
          lieAction (B := B) W Y w = 0

end ClassicalFPP.BottomLayerCartan

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (δ : CompactType A₀)

local notation "T" => P.compactTypePairModule C.ambientPoints δ
local notation "OT" => Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints (T)

/-- The original highest weight passes to the actual rational quotient
whenever its grading is diagonalizable and the highest weight is maximal. -/
theorem compactType_nilradical_highest_of_grading (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ ξ)
    (hdiag : (⨆ t : ℂ, ((T).action Q.compactGradingElement).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, (ξ C.compactGrading).re < t.re →
      ((T).action Q.compactGradingElement).eigenspace t = ⊥) :
    C.HasLeviHighestWeight
      (Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints (OT)) ξ := by
  letI : FiniteDimensional ℂ (T).V := by
    change FiniteDimensional ℂ (Fin δ.dim → ℂ)
    infer_instance
  obtain ⟨v, hv, hcart, hpos⟩ :=
    (P.compactTypePairModule_highest_iff C.ambientPoints D δ ξ).mp hδ
  have hG : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  have hHv : (T).action Q.compactGradingElement v = ξ C.compactGrading • v :=
    (congrArg (fun X : P.k ↦ (T).action X v) hG).trans (hcart C.compactGrading)
  exact Q.compactType_nilradicalProjection_highest C.ambientPoints C.leviPoints (T) C ξ v
    (Q.compactType_nilradicalProjection_ne_zero_of_maximal C.ambientPoints C.leviPoints
      (T) (ξ C.compactGrading) hdiag hmax v hv hHv) hcart hpos

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "F" => originalNativeCompactLieEquiv (n + 1)

/-- Evaluation of an original compact weight on an original diagonal parameter. -/
theorem originalNativeCompactWeight_parameter (a : Fin (n + 1) → ℂ)
    (c : Fin (n + 1) → ℝ) :
    originalNativeCompactWeight (n + 1) a
      ⟨⟨originalNativeParameterElement (n + 1) c,
        originalNativeParameterElement_compact (n + 1) c⟩,
        originalNativeParameterElement_mem_compactCartan (n + 1) c⟩ =
      ∑ i, a i * (c i : ℂ) := by
  simp only [originalNativeCompactWeight, Module.Basis.constr_apply_fintype,
    originalNativeCompactCartanBasis]
  change (∑ i, ((F)
    ⟨originalNativeParameterElement (n + 1) c,
      originalNativeParameterElement_compact (n + 1) c⟩).diag i • a i) = _
  rw [originalNativeCompactLieEquiv_parameter]
  simp only [Matrix.diag_diagonal, smul_eq_mul, mul_comm]

/-- In the actual original symplectic quotient, the canonical image of an
original highest vector is nonzero and has the prescribed Levi highest weight. -/
theorem originalCompactType_nilradical_highest_of_parameter
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (P) B) (C : BottomLayerCartan (D) Q)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (c : Fin (n + 1) → ℝ) (hc : Antitone c)
    (hG : (Q.grading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) =
      originalNativeParameterElement (n + 1) c)
    (ν : Fin (n + 1) → ℤ)
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ)))) :
    let T := (P).compactTypePairModule C.ambientPoints δ
    let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
    C.HasLeviHighestWeight
      (Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT)
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) := by
  let T := (P).compactTypePairModule C.ambientPoints δ
  letI : FiniteDimensional ℂ T.V := by
    change FiniteDimensional ℂ (Fin δ.dim → ℂ)
    infer_instance
  let ξ := originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))
  let z : ℂ := ∑ i, (ν i : ℂ) * (c i : ℂ)
  let G : (P).k := ⟨originalNativeParameterElement (n + 1) c,
    originalNativeParameterElement_compact (n + 1) c⟩
  have hCG : (C.compactGrading : (P).k) = G := by
    apply Subtype.ext
    exact ((C.include_eq C.compactGrading).symm.trans
      (congrArg Subtype.val C.grading_eq)).trans hG
  have hQG : Q.compactGradingElement = G := Subtype.ext hG
  have hz : ξ C.compactGrading = z := by
    have he : C.compactGrading =
        ⟨G, originalNativeParameterElement_mem_compactCartan (n + 1) c⟩ := Subtype.ext hCG
    exact (congrArg ξ he).trans (originalNativeCompactWeight_parameter n _ c)
  have hs := originalCompactType_diagonalGrading n C.ambientPoints δ
    C.ambientConnected ν hδ c hc
  let assertion (U : Module.End ℂ (Fin δ.dim → ℂ)) : Prop :=
    (⨆ t : ℂ, U.eigenspace t) = ⊤ ∧ ∀ t : ℂ, z.re < t.re → U.eigenspace t = ⊥
  have hd : assertion ((P).compactRationalAction δ.action G) := ⟨hs.1, hs.2.2⟩
  have he : T.action Q.compactGradingElement = (P).compactRationalAction δ.action G :=
    (congrArg (fun X : (P).k ↦ T.action X) hQG).trans rfl
  have hg : assertion (T.action Q.compactGradingElement) := (congrArg assertion he).mpr hd
  exact Q.compactType_nilradical_highest_of_grading C δ ξ hδ hg.1 fun t ht ↦
    hg.2 t ((congrArg (fun a : ℂ ↦ a.re < t.re) hz).mp ht)

end ClassicalFPP.SectionFour
