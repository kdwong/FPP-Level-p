import ClassicalFPP.SectionFiveQuaternionicSiegelBottomInput
import ClassicalFPP.SectionFiveQuaternionicSiegelLeviComparison
import ClassicalFPP.SectionFiveQuaternionicOriginalNoncompact
import ClassicalFPP.SectionFiveQuaternionicSiegelRadical
import ClassicalFPP.SymplecticPositiveBlockGrading

/-! The noncompact nilradical and weight shift of the original Siegel parabolic. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
private local instance siegelShiftOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicSiegelGrading p q
local notation "h" => quaternionicFullCartan ε hε

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

private theorem siegelGrading_image :
    (E) (H).val = symplecticLevi (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) := by
  apply Subtype.ext
  rw [quaternionicSiegelGrading_matrix]
  change symplecticBlockGrading (Fin p ⊕ Fin q) = symplecticLeviMatrix 1
  simp only [symplecticLeviMatrix, Matrix.transpose_one, symplecticBlockGrading]

/-- The positive radical of the constant grading is the upper symplectic nilradical. -/
theorem quaternionicSiegel_positive_mem_iff (X : ℂ ⊗[ℝ]
    quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :
    X ∈ positiveRootSubalgebra h H ↔ (E) X ∈ symplecticUpperSpace (Fin p ⊕ Fin q) := by
  constructor
  · have hle : (positiveRootSubalgebra h H).toSubmodule ≤
        (symplecticUpperSpace (Fin p ⊕ Fin q)).comap (E).toLinearMap := by
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun a ↦ iSup_le fun ha Y hY ↦ ?_
      apply symplectic_positive_eigen_mem_upper (a H) ha
      calc
        ⁅symplecticLevi 1, (E) Y⁆ = (E) ⁅(H).val, Y⁆ := by
          rw [← siegelGrading_image p q, (E).map_lie]
        _ = (a H) • (E) Y := by
          have hb : ⁅(H).val, Y⁆ = (a H) • Y :=
            IsKilling.lie_eq_smul_of_mem_rootSpace hY H
          rw [hb, map_smul]
    exact fun hX ↦ hle hX
  · intro hX
    apply cartan_positive_eigenspace_le h H (z := (2 : ℂ)) (by norm_num)
    apply Module.End.mem_eigenspace_iff.mpr
    apply (E).injective
    change (E) ⁅(H).val, X⁆ = (E) ((2 : ℂ) • X)
    rw [(E).map_lie, siegelGrading_image p q, map_smul]
    exact symplectic_upper_grading_lie ((E) X) hX

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "Coord" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing Coord := inferInstance
private local instance : HopfAlgebra ℂ Coord := inferInstance

private theorem siegel_noncompact_mem_iff (X : G) :
    X ∈ (Q).u ∧ X ∈ (P).p ↔ (E) X ∈ siegelNoncompactRadical (Fin p) (Fin q) := by
  rw [siegelNoncompactRadical_mem]
  have hθ : X ∈ (P).p ↔
      (E) X ∈ quaternionicNoncompactSpace (I := Fin p) (J := Fin q) :=
    (cartan_noncompact_iff_theta_neg P X).trans
      (originalQuaternionic_noncompact_mem_iff p q X).symm
  rw [hθ]
  change (X ∈ positiveRootSubalgebra h H ∧
    (E) X ∈ LinearMap.range quaternionicMixedEmbedding) ↔ _
  rw [quaternionicSiegel_positive_mem_iff, quaternionicMixedEmbedding_range]
  have hD : (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ)) 0 0
        (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ)) := by
    rw [quaternionicSignatureForm_complex]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [signaturePlaneSign, Matrix.diagonal_apply, Matrix.one_apply, Matrix.fromBlocks]
    all_goals split_ifs <;> simp only [neg_zero]
  rw [hD]

/-- The original complexification identifies the actual noncompact radical with the mixed matrices. -/
def quaternionicSiegelNoncompactRadicalEquiv :
    (Q).noncompactRadicalSubspace ≃ₗ[ℂ] siegelNoncompactRadical (Fin p) (Fin q) := by
  let F : (Q).noncompactRadicalSubspace →ₗ[ℂ] siegelNoncompactRadical (Fin p) (Fin q) := {
    toFun X := ⟨(E) (X.val : G),
      (siegel_noncompact_mem_iff p q α β hα hβ i₀ _).mp ⟨X.val.property, X.property⟩⟩
    map_add' X Y := Subtype.ext ((E).map_add _ _)
    map_smul' c X := Subtype.ext ((E).map_smul c _) }
  apply LinearEquiv.ofBijective F
  constructor
  · intro X Y hXY
    exact Subtype.ext (Subtype.ext ((E).injective (congrArg Subtype.val hXY)))
  · intro Y
    have hY := (siegel_noncompact_mem_iff p q α β hα hβ i₀ ((E).symm Y.val)).mpr
      (by simpa only [(E).apply_symm_apply] using Y.property)
    exact ⟨⟨⟨(E).symm Y.val, hY.1⟩, hY.2⟩, Subtype.ext ((E).apply_symm_apply Y.val)⟩

theorem quaternionicSiegelNoncompactRadicalEquiv_val (X : (Q).noncompactRadicalSubspace) :
    (quaternionicSiegelNoncompactRadicalEquiv p q α β hα hβ i₀ X).val =
      (E) (X.val : G) := rfl

/-- The original compact Cartan acts by the diagonal matrices in its two prescribed rows. -/
theorem quaternionicCompactCartan_matrix (T : originalQuaternionicCompactCartan p q) :
    (E) ((T.val : (P).k) : G) = symplecticLevi (Matrix.fromBlocks
      (Matrix.diagonal (originalQuaternionicCompactCartanCoordinates p q T).1) 0 0
      (Matrix.diagonal (originalQuaternionicCompactCartanCoordinates p q T).2)) := by
  let U := quaternionicFullCartanEquiv ε hε (originalQuaternionicCartanEquiv p q T)
  calc
    _ = U.val := rfl
    _ = symplecticLevi (Matrix.diagonal (minusculeCartanEquiv U)) := minusculeCartan_eq_levi U
    _ = symplecticLevi (Matrix.diagonal (Sum.elim
        (originalQuaternionicCompactCartanCoordinates p q T).1
        (originalQuaternionicCompactCartanCoordinates p q T).2)) :=
      congrArg (fun a ↦ symplecticLevi (Matrix.diagonal a))
        (originalQuaternionicCartanEquiv_coordinates p q T)
    _ = _ := congrArg symplecticLevi (by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply, Matrix.fromBlocks])

set_option maxHeartbeats 600000 in
/-- The existing mixed-matrix trace formula gives the original compact weight shift. -/
theorem quaternionic_noncompactShift_of_matrix_equiv
    {Rcoord : Type} [CommRing Rcoord] [HopfAlgebra ℂ Rcoord]
    (R : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) Rcoord)
    (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) R)
    (e : R.noncompactRadicalSubspace ≃ₗ[ℂ] siegelNoncompactRadical (Fin p) (Fin q))
    (he : ∀ X, (e X).val = (E) ((X : R.u) : G)) :
    C.noncompactShift = originalQuaternionicCoordinateWeight p q
      (Sum.elim (fun _ : Fin p ↦ (q : ℂ)) (fun _ : Fin q ↦ (p : ℂ))) := by
  apply LinearMap.ext
  intro T
  letI := R.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  let A := RationalComodule.lieAction (B := Rcoord) R.noncompactRadicalSubspace (C.tangent T)
  let a := (originalQuaternionicCompactCartanCoordinates p q T).1
  let b := (originalQuaternionicCompactCartanCoordinates p q T).2
  have hT : (E) ((T.val : (P).k) : G) =
      symplecticLevi (Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b)) :=
    quaternionicCompactCartan_matrix p q T
  have hint (X : R.noncompactRadicalSubspace) :
      e (A X) = siegelNoncompactAdjoint (Matrix.diagonal a) (Matrix.diagonal b) (e X) := by
    apply Subtype.ext
    calc
      (e (A X)).val = (E) ((A X : R.u) : G) := he _
      _ = (E) ⁅R.leviPair.inclusion (C.tangent T), ((X : R.u) : G)⁆ :=
        congrArg (E) (noncompact_lieAction_bracket R C.ambientPoints C.leviPoints
          (C.tangent T) X)
      _ = (E) ⁅((T.val : (P).k) : G), ((X : R.u) : G)⁆ :=
        congrArg (fun z : G ↦ (E) ⁅z, ((X : R.u) : G)⁆) (C.tangent_eq T)
      _ = ⁅(E) ((T.val : (P).k) : G), (E) ((X : R.u) : G)⁆ := (E).map_lie _ _
      _ = ⁅symplecticLevi (Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b)),
          (e X).val⁆ := congrArg₂ (fun z x ↦ ⁅z, x⁆) hT (he X).symm
      _ = (siegelNoncompactAdjoint (Matrix.diagonal a) (Matrix.diagonal b) (e X)).val := rfl
  have hconj : e.conj A = siegelNoncompactAdjoint (Matrix.diagonal a) (Matrix.diagonal b) := by
    apply LinearMap.ext
    intro X
    change e (A (e.symm X)) = _
    simpa only [e.apply_symm_apply] using hint (e.symm X)
  have ht : LinearMap.trace ℂ R.noncompactRadicalSubspace A =
      (q : ℂ) * (∑ i, a i) + (p : ℂ) * (∑ j, b j) := by
    calc
      _ = LinearMap.trace ℂ (siegelNoncompactRadical (Fin p) (Fin q)) (e.conj A) :=
        (LinearMap.trace_conj' A e).symm
      _ = LinearMap.trace ℂ (siegelNoncompactRadical (Fin p) (Fin q))
          (siegelNoncompactAdjoint (Matrix.diagonal a) (Matrix.diagonal b)) :=
        congrArg (LinearMap.trace ℂ (siegelNoncompactRadical (Fin p) (Fin q))) hconj
      _ = _ := by
        simpa only [Fintype.card_fin, Matrix.trace_diagonal] using
          siegelNoncompactAdjoint_trace (Matrix.diagonal a) (Matrix.diagonal b)
  have hw : originalQuaternionicCoordinateWeight p q
      (Sum.elim (fun _ : Fin p ↦ (q : ℂ)) (fun _ : Fin q ↦ (p : ℂ))) T =
        (q : ℂ) * (∑ i, a i) + (p : ℂ) * (∑ j, b j) := by
    calc
      _ = originalQuaternionicCompactWeightEquiv p q
          (minusculeRowWeight (fun _ : Fin p ↦ (q : ℂ)),
            minusculeRowWeight (fun _ : Fin q ↦ (p : ℂ))) T :=
        congrArg (fun w : Module.Dual ℂ (originalQuaternionicCompactCartan p q) ↦ w T)
          (originalQuaternionicCoordinateWeight_factors p q _ _)
      _ = _ := by
        simp only [originalQuaternionicCompactWeightEquiv_apply, minusculeRowWeight,
          LinearMap.sum_apply, LinearMap.smul_apply, minusculeCartanCoordinate_apply,
          smul_eq_mul, Finset.mul_sum]
        rfl
  change LinearMap.trace ℂ R.noncompactRadicalSubspace A = _
  exact ht.trans hw.symm

/-- The actual Siegel noncompact shift is `(q,...,q | p,...,p)`. -/
theorem quaternionicSiegel_noncompactShift
    (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q) :
    C.noncompactShift = originalQuaternionicCoordinateWeight p q
      (Sum.elim (fun _ : Fin p ↦ (q : ℂ)) (fun _ : Fin q ↦ (p : ℂ))) :=
  quaternionic_noncompactShift_of_matrix_equiv p q (Q) C
    (quaternionicSiegelNoncompactRadicalEquiv p q α β hα hβ i₀)
    (quaternionicSiegelNoncompactRadicalEquiv_val p q α β hα hβ i₀)

end ClassicalFPP.SectionFive
