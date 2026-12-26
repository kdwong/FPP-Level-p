import ClassicalFPP.SectionFiveQuaternionicSiegelCompactTypes
import ClassicalFPP.SectionFiveQuaternionicSiegelShift
import ClassicalFPP.SectionFiveMinusculePositiveMatrices
import ClassicalFPP.SectionFiveQuaternionicStandardPositive
import ClassicalFPP.SectionFourUnitaryHighestDifferential

/-! The prescribed unitary compact coordinates and the original Siegel highest-vector equations. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
private local instance siegelHighestOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "Coord" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "φ" => quaternionicSiegelCompactHopfEquiv p q
local notation "U" => quaternionicSiegelLeviUniversalMatrix p q
local notation "V" => compactUnitaryFactorUniversal p q
local notation "L" => quaternionicSiegelGradedLeviPair p q
local notation "K" => compactUnitaryFactorCoordinates p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal compactUnitaryFactorCoordinates
private local instance : CommRing Coord := inferInstance
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

private theorem native_topEntry (i j : Fin p) :
    (V).val (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = (K).topEntry i j := by
  simpa [compactFactorMatrixBlocks] using
    congrArg (fun M : Matrix (Fin (p + q)) (Fin (p + q)) S ↦
      M (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)))
      (compactUnitaryFactorUniversal_coordinate_entries p q)

private theorem native_bottomEntry (i j : Fin q) :
    (V).val (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) = (K).bottomEntry i j := by
  simpa [compactFactorMatrixBlocks] using
    congrArg (fun M : Matrix (Fin (p + q)) (Fin (p + q)) S ↦
      M (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)))
      (compactUnitaryFactorUniversal_coordinate_entries p q)

private theorem siegel_upper_pullback (s t : Idx) :
    (φ).symm ((V).val (finSumFinEquiv s) (finSumFinEquiv t)) = (U) (.inl s) (.inl t) := by
  calc
    _ = (φ).symm ((φ) ((quaternionicSiegelLeviUniversalFinGL p q).val
        (finSumFinEquiv s) (finSumFinEquiv t))) :=
      congrArg (φ).symm (quaternionicSiegelCompactHopfEquiv_upper p q
        (finSumFinEquiv s) (finSumFinEquiv t)).symm
    _ = (quaternionicSiegelLeviUniversalFinGL p q).val
        (finSumFinEquiv s) (finSumFinEquiv t) := (φ).symm_apply_apply _
    _ = _ := by
      change (U) (.inl (finSumFinEquiv.symm (finSumFinEquiv s)))
        (.inl (finSumFinEquiv.symm (finSumFinEquiv t))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem tangent_upperSlot (D : AlgebraicGroupLieAlgebra ℂ Coord) (s t : Idx) :
    tangentFunctional S (coordinateTangentMap (φ).symm.toBialgHom D)
        ((V).val (finSumFinEquiv s) (finSumFinEquiv t)) =
      ((E) ((L).inclusion D).val).val (.inl s) (.inl t) := by
  calc
    _ = tangentFunctional Coord D
        ((φ).symm ((V).val (finSumFinEquiv s) (finSumFinEquiv t))) :=
      LinearMap.congr_fun (coordinateTangentMap_functional (φ).symm.toBialgHom D) _
    _ = tangentFunctional Coord D ((U) (.inl s) (.inl t)) :=
      congrArg (tangentFunctional Coord D) (siegel_upper_pullback p q s t)
    _ = _ := (congrArg (fun M : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
      M (.inl s) (.inl t)) (quaternionicSiegelCompactTangent_matrix p q D)).symm

theorem quaternionicSiegel_tangent_topEntry
    (D : AlgebraicGroupLieAlgebra ℂ Coord) (i j : Fin p) :
    tangentFunctional S (coordinateTangentMap (φ).symm.toBialgHom D) ((K).topEntry i j) =
      ((E) ((L).inclusion D).val).val (.inl (.inl i)) (.inl (.inl j)) :=
  (congrArg (tangentFunctional S (coordinateTangentMap (φ).symm.toBialgHom D))
    (native_topEntry p q i j)).symm.trans (tangent_upperSlot p q D (.inl i) (.inl j))

theorem quaternionicSiegel_tangent_bottomEntry
    (D : AlgebraicGroupLieAlgebra ℂ Coord) (i j : Fin q) :
    tangentFunctional S (coordinateTangentMap (φ).symm.toBialgHom D) ((K).bottomEntry i j) =
      ((E) ((L).inclusion D).val).val (.inl (.inr i)) (.inl (.inr j)) :=
  (congrArg (tangentFunctional S (coordinateTangentMap (φ).symm.toBialgHom D))
    (native_bottomEntry p q i j)).symm.trans (tangent_upperSlot p q D (.inr i) (.inr j))

private theorem coordinateWeight_apply (a : Fin p → ℂ) (b : Fin q → ℂ)
    (T : originalQuaternionicCompactCartan p q) :
    originalQuaternionicCoordinateWeight p q (Sum.elim a b) T =
      (∑ i, a i * (originalQuaternionicCompactCartanCoordinates p q T).1 i) +
        ∑ j, b j * (originalQuaternionicCompactCartanCoordinates p q T).2 j := by
  calc
    _ = originalQuaternionicCompactWeightEquiv p q (minusculeRowWeight a, minusculeRowWeight b) T :=
      congrArg (fun w : Module.Dual ℂ (originalQuaternionicCompactCartan p q) ↦ w T)
        (originalQuaternionicCoordinateWeight_factors p q a b)
    _ = _ := by
      simp only [originalQuaternionicCompactWeightEquiv_apply, minusculeRowWeight,
        LinearMap.sum_apply, LinearMap.smul_apply, minusculeCartanCoordinate_apply, smul_eq_mul]
      rfl

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q

set_option maxHeartbeats 200000 in
/-- The standard unitary highest-vector conditions give the actual original compact Levi highest weight. -/
theorem quaternionicSiegelLeviType_highest
    (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q)
      (quaternionicSiegelProperParabolic p q α β hα hβ i₀))
    (θ : CompactType (CompactUnitaryFactorAlgebra p q)) (μ : UnitaryWeight p q)
    (hθ : (K).HasHighestWeight θ μ) :
    (C).IsLeviHighestWeight (quaternionicSiegelLeviType p q θ)
      (originalQuaternionicCoordinateWeight p q
        (Sum.elim (fun i ↦ (μ.top i : ℂ)) (fun j ↦ (μ.bottom j : ℂ)))) := by
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      let hn := unitaryCompact_highestVector_differential (K) θ μ hθ
  let v := hn.choose
  have hv := hn.choose_spec.1
  have hvT := hn.choose_spec.2.1
  have hvN := hn.choose_spec.2.2
  dsimp only [BottomLayerCartan.IsLeviHighestWeight]
  refine ⟨v, hv, ?_, ?_⟩
  · intro T
    let a := (originalQuaternionicCompactCartanCoordinates p q T).1
    let b := (originalQuaternionicCompactCartanCoordinates p q T).2
    let Dt := coordinateTangentMap (φ).symm.toBialgHom ((C).tangent T)
    have hm : ((E) ((L).inclusion ((C).tangent T)).val).val =
        (symplecticLevi (Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b))).val :=
      (congrArg (fun x : G ↦ ((E) x).val) ((C).tangent_eq T)).trans
        (congrArg Subtype.val (quaternionicCompactCartan_matrix p q T))
    have hTa (i j : Fin p) : tangentFunctional S Dt ((K).topEntry i j) =
        Matrix.diagonal a i j :=
      (quaternionicSiegel_tangent_topEntry p q ((C).tangent T) i j).trans
        (congrArg (fun M : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
          M (.inl (.inl i)) (.inl (.inl j))) hm)
    have hTb (i j : Fin q) : tangentFunctional S Dt ((K).bottomEntry i j) =
        Matrix.diagonal b i j :=
      (quaternionicSiegel_tangent_bottomEntry p q ((C).tangent T) i j).trans
        (congrArg (fun M : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
          M (.inl (.inr i)) (.inl (.inr j))) hm)
    have hunit := hvT Dt
      (fun i j hij ↦ (hTa i j).trans (Matrix.diagonal_apply_ne a hij))
      (fun i j hij ↦ (hTb i j).trans (Matrix.diagonal_apply_ne b hij))
    have hw := coordinateWeight_apply p q (fun i ↦ (μ.top i : ℂ))
      (fun j ↦ (μ.bottom j : ℂ)) T
    calc
      _ = LinearMap.tensorComponent (tangentFunctional S Dt) (θ.action.coact v) :=
        quaternionicSiegelLeviType_differential p q θ ((C).tangent T) v
      _ = ((∑ i, (μ.top i : ℂ) * a i) + ∑ j, (μ.bottom j : ℂ) * b j) • v := by
        simpa only [hTa, hTb, Matrix.diagonal_apply_eq] using hunit
      _ = _ := congrArg (fun z : ℂ ↦ z • v) hw.symm
  · intro D hD
    obtain ⟨Y, hY, hYD⟩ := hD
    have hpos :
        (originalQuaternionicCompactLieEquiv p q Y).1 ∈
          positiveRootSubalgebra (minusculeCartan (I := Fin p)) (minusculeStandardPositiveElement p) ∧
        (originalQuaternionicCompactLieEquiv p q Y).2 ∈
          positiveRootSubalgebra (minusculeCartan (I := Fin q)) (minusculeStandardPositiveElement q) := by
      change Y ∈ (positiveRootSubalgebra (originalQuaternionicCompactCartan p q)
        (originalQuaternionicStandardPositiveElement p q)).toSubmodule at hY
      rw [originalQuaternionicStandardPositiveSubalgebra p q] at hY
      exact hY
    have hm : ((E) ((L).inclusion D).val).val =
        (quaternionicCompactBlockLieHom (Fin p) (Fin q)
          (originalQuaternionicCompactLieEquiv p q Y)).val :=
      (congrArg (fun x : G ↦ ((E) x).val) hYD.symm).trans
        (congrArg Subtype.val (originalQuaternionicCompactLieEquiv_matrix p q Y))
    let Dt := coordinateTangentMap (φ).symm.toBialgHom D
    have hTa (i j : Fin p) : tangentFunctional S Dt ((K).topEntry i j) =
        (originalQuaternionicCompactLieEquiv p q Y).1.val (.inl i) (.inl j) := by
      refine (quaternionicSiegel_tangent_topEntry p q D i j).trans ?_
      simpa [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
        Matrix.fromBlocks] using congrArg
          (fun M : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
            M (.inl (.inl i)) (.inl (.inl j))) hm
    have hTb (i j : Fin q) : tangentFunctional S Dt ((K).bottomEntry i j) =
        (originalQuaternionicCompactLieEquiv p q Y).2.val (.inl i) (.inl j) := by
      refine (quaternionicSiegel_tangent_bottomEntry p q D i j).trans ?_
      simpa [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
        Matrix.fromBlocks] using congrArg
          (fun M : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
            M (.inl (.inr i)) (.inl (.inr j))) hm
    exact (quaternionicSiegelLeviType_differential p q θ D v).trans
      (hvN Dt
        (fun i j hij ↦ (hTa i j).trans (minusculeStandardPositive_upperLeft p hpos.1 i j hij))
        (fun i j hij ↦ (hTb i j).trans (minusculeStandardPositive_upperLeft q hpos.2 i j hij)))

end ClassicalFPP.SectionFive
