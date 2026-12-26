import ClassicalFPP.SectionFiveQuaternionicSiegelShift
import ClassicalFPP.ParabolicDeterminantCharacter
import ClassicalFPP.SectionFourParabolicCharacterHighest

/-! The full nilradical determinant and its common compact weight. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
private local instance siegelDeterminantOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "Coord" => quaternionicSiegelCompactLeviCoordinateAlgebra p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing Coord := inferInstance
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀

/-- The actual full Siegel radical is the upper symmetric-matrix space. -/
def quaternionicSiegelRadicalEquiv :
    (Q).u ≃ₗ[ℂ] symplecticUpperSpace (Fin p ⊕ Fin q) :=
  (E).toLinearEquiv.ofSubmodules (Q).u.toSubmodule
    (symplecticUpperSpace (Fin p ⊕ Fin q)) (by
      ext Y
      constructor
      · rintro ⟨X, hX, rfl⟩
        exact (quaternionicSiegel_positive_mem_iff p q X).mp hX
      · intro hY
        refine ⟨(E).symm Y, ?_, (E).apply_symm_apply Y⟩
        exact (quaternionicSiegel_positive_mem_iff p q _).mpr
          (by simpa only [(E).apply_symm_apply] using hY))

theorem quaternionicSiegelRadicalEquiv_val (X : (Q).u) :
    (quaternionicSiegelRadicalEquiv p q α β hα hβ i₀ X).val = (E) X.val := rfl

/-- The full radical trace is the already established symmetric-square trace. -/
theorem quaternionic_radicalTrace_of_matrix_equiv
    {Rcoord : Type} [CommRing Rcoord] [HopfAlgebra ℂ Rcoord]
    (R : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) Rcoord)
    (e : R.u ≃ₗ[ℂ] symplecticUpperSpace (Fin p ⊕ Fin q))
    (he : ∀ X, (e X).val = (E) X.val)
    (X : R.l) (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (hX : (E) X.val = symplecticLevi A) :
    R.determinantTrace X = ((p + q + 1 : ℕ) : ℂ) * A.trace := by
  let T := R.radicalAction (LieSubalgebra.inclusion R.levi_le_parabolic X)
  have hint (Y : R.u) : e (T Y) = symplecticUpperAdjoint A (e Y) := by
    apply Subtype.ext
    calc
      (e (T Y)).val = (E) (T Y).val := he _
      _ = (E) ⁅X.val, Y.val⁆ := congrArg (E) (R.radical_lie _ Y)
      _ = ⁅(E) X.val, (E) Y.val⁆ := (E).map_lie _ _
      _ = ⁅symplecticLevi A, (e Y).val⁆ :=
        congrArg₂ (fun z y ↦ ⁅z, y⁆) hX (he Y).symm
      _ = (symplecticUpperAdjoint A (e Y)).val := rfl
  have hconj : e.conj T = symplecticUpperAdjoint A := by
    apply LinearMap.ext
    intro Y
    change e (T (e.symm Y)) = _
    simpa only [e.apply_symm_apply] using hint (e.symm Y)
  change LinearMap.trace ℂ R.u T = _
  calc
    _ = LinearMap.trace ℂ (symplecticUpperSpace (Fin p ⊕ Fin q)) (e.conj T) :=
      (LinearMap.trace_conj' T e).symm
    _ = LinearMap.trace ℂ (symplecticUpperSpace (Fin p ⊕ Fin q)) (symplecticUpperAdjoint A) :=
      congrArg (LinearMap.trace ℂ (symplecticUpperSpace (Fin p ⊕ Fin q))) hconj
    _ = _ := by
      simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        symplecticUpperAdjoint_trace A

/-- The nilradical determinant adds the same `p+q+1` to every compact coordinate. -/
theorem quaternionicSiegel_determinantWeight
    (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q) :
    parabolicCharacterWeight C (Q).determinantPairCharacter =
      originalQuaternionicCoordinateWeight p q (fun _ ↦ ((p + q + 1 : ℕ) : ℂ)) := by
  apply LinearMap.ext
  intro T
  let a := (originalQuaternionicCompactCartanCoordinates p q T).1
  let b := (originalQuaternionicCompactCartanCoordinates p q T).2
  let A := Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b)
  have htrA : A.trace = (∑ i, a i) + (∑ j, b j) := by
    simp [A, Matrix.trace, Matrix.diag, Matrix.fromBlocks]
  have hT : (E) (((Q).leviPair.inclusion (C.tangent T) : (Q).l) : G) =
      symplecticLevi A :=
    (congrArg (E) (C.tangent_eq T)).trans (quaternionicCompactCartan_matrix p q T)
  have ht := quaternionic_radicalTrace_of_matrix_equiv p q (Q)
    (quaternionicSiegelRadicalEquiv p q α β hα hβ i₀)
    (quaternionicSiegelRadicalEquiv_val p q α β hα hβ i₀)
    ((Q).leviPair.inclusion (C.tangent T)) A hT
  have hw : originalQuaternionicCoordinateWeight p q (fun _ ↦ ((p + q + 1 : ℕ) : ℂ)) T =
      ((p + q + 1 : ℕ) : ℂ) * A.trace := by
    have hc : (fun _ : Fin p ⊕ Fin q ↦ ((p + q + 1 : ℕ) : ℂ)) =
        Sum.elim (fun _ : Fin p ↦ ((p + q + 1 : ℕ) : ℂ))
          (fun _ : Fin q ↦ ((p + q + 1 : ℕ) : ℂ)) := by
      funext i
      cases i <;> rfl
    calc
      _ = originalQuaternionicCoordinateWeight p q
          (Sum.elim (fun _ : Fin p ↦ ((p + q + 1 : ℕ) : ℂ))
            (fun _ : Fin q ↦ ((p + q + 1 : ℕ) : ℂ))) T :=
        congrArg (fun f ↦ originalQuaternionicCoordinateWeight p q f T) hc
      _ = originalQuaternionicCompactWeightEquiv p q
          (minusculeRowWeight (fun _ : Fin p ↦ ((p + q + 1 : ℕ) : ℂ)),
            minusculeRowWeight (fun _ : Fin q ↦ ((p + q + 1 : ℕ) : ℂ))) T :=
        congrArg (fun w : Module.Dual ℂ (originalQuaternionicCompactCartan p q) ↦ w T)
          (originalQuaternionicCoordinateWeight_factors p q _ _)
      _ = _ := by
        simp only [originalQuaternionicCompactWeightEquiv_apply, minusculeRowWeight,
          LinearMap.sum_apply, LinearMap.smul_apply, minusculeCartanCoordinate_apply,
          smul_eq_mul]
        change (∑ i, ((p + q + 1 : ℕ) : ℂ) * a i) +
          (∑ j, ((p + q + 1 : ℕ) : ℂ) * b j) = _
        rw [htrA, mul_add, Finset.mul_sum, Finset.mul_sum]
  change (Q).determinantTrace ((Q).leviPair.inclusion (C.tangent T)) = _
  exact ht.trans hw.symm

end ClassicalFPP.SectionFive
