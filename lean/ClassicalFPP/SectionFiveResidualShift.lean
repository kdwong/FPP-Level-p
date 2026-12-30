import ClassicalFPP.BottomLayerResidualShift
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import ClassicalFPP.SectionFiveSites
import ClassicalFPP.SectionFiveMinusculeCoroots

/-! The noncompact determinant weight on the quaternionic residual Cartan. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

section Factor
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)
  {I : Type*} [Fintype I] [DecidableEq I]

private theorem symplectic_factor_bracket
    (f : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ P.k) (a : I → ℂ)
    (hf : ∀ X, ⁅(C.compactGrading : P.k), f X⁆ =
      f ⁅SectionFour.symplecticLevi (Matrix.diagonal a), X⁆)
    (i : I) (hi : a i = 0) (T : D.h)
    (hT : f (minusculeDiagonal (Pi.single i 1)).val = (T : P.k)) :
    ∃ x y : P.k, (x : ℂ ⊗[ℝ] g₀) ∈ Q.l ∧ (y : ℂ ⊗[ℝ] g₀) ∈ Q.l ∧ ⁅x,y⁆ = (T : P.k) := by
  have hZ : (Q.grading : ℂ ⊗[ℝ] g₀) = ((C.compactGrading : P.k) : ℂ ⊗[ℝ] g₀) :=
    (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  refine ⟨f (minusculeLongRoot i),f (minusculeNegativeLongRoot i),?_,?_,?_⟩
  · apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
    rw [hZ]
    have he := hf (minusculeLongRoot i)
    rw [minusculeLongRoot_cartan, hi, mul_zero, zero_smul, map_zero] at he
    exact congrArg P.k.incl he
  · apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
    rw [hZ]
    have he := hf (minusculeNegativeLongRoot i)
    rw [minusculeNegativeLongRoot_cartan, hi, mul_zero, zero_smul, map_zero] at he
    exact congrArg P.k.incl he
  · rw [← f.map_lie, minusculeLongRoot_bracket, hT]
end Factor

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "E" => originalQuaternionicCompactLieEquiv p q
local notation "K" => originalQuaternionicCompactCartanEquiv p q
local notation "A" => originalQuaternionicCompactCartanCoordinates p q
local notation "b" => originalQuaternionicCompactCartanBasis p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

attribute [local irreducible] originalQuaternionicCompactLieEquiv
  originalQuaternionicCompactCartanEquiv

private theorem minusculeCartanEquiv_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℂ) : minusculeCartanEquiv (minusculeDiagonal a) = a := by
  funext i
  exact minusculeCartanCoordinate_diagonal i a

private def leftCompactFactor : LieAlgebra.Symplectic.sp (Fin p) ℂ →ₗ⁅ℂ⁆ (P).k :=
  (E).symm.toLieHom.comp (LieHom.inl ℂ _ _)

private def rightCompactFactor : LieAlgebra.Symplectic.sp (Fin q) ℂ →ₗ⁅ℂ⁆ (P).k :=
  (E).symm.toLieHom.comp (LieHom.inr ℂ _ _)

private theorem leftCompactFactor_cartan (G : originalQuaternionicCompactCartan p q)
    (X : LieAlgebra.Symplectic.sp (Fin p) ℂ) :
    ⁅G.val, leftCompactFactor (p := p) (q := q) X⁆ = leftCompactFactor (p := p) (q := q)
      ⁅SectionFour.symplecticLevi (Matrix.diagonal (A G).1), X⁆ := by
  let f := leftCompactFactor (p := p) (q := q)
  have hf (Y) : E (f Y) = (Y, 0) := (E).apply_symm_apply _
  have hG : E G.val = ((K G).1.val, (K G).2.val) :=
    originalQuaternionicCompactCartanEquiv_val p q G
  have hd : (K G).1.val = SectionFour.symplecticLevi (Matrix.diagonal (A G).1) :=
    minusculeCartan_eq_levi (K G).1
  apply (E).injective
  calc
    E ⁅G.val, f X⁆ = ⁅E G.val, E (f X)⁆ := (E).map_lie _ _
    _ = ⁅E G.val, (X, 0)⁆ := congrArg (fun Y ↦ ⁅E G.val, Y⁆) (hf X)
    _ = ⁅((K G).1.val, (K G).2.val), (X, 0)⁆ :=
      congrArg (fun Y ↦ ⁅Y, (X, 0)⁆) hG
    _ = (⁅(K G).1.val, X⁆, 0) := Prod.ext rfl (lie_zero _)
    _ = (⁅SectionFour.symplecticLevi (Matrix.diagonal (A G).1), X⁆, 0) :=
      Prod.ext (congrArg (fun Y ↦ ⁅Y, X⁆) hd) rfl
    _ = E (f _) := (hf _).symm

private theorem rightCompactFactor_cartan (G : originalQuaternionicCompactCartan p q)
    (X : LieAlgebra.Symplectic.sp (Fin q) ℂ) :
    ⁅G.val, rightCompactFactor (p := p) (q := q) X⁆ = rightCompactFactor (p := p) (q := q)
      ⁅SectionFour.symplecticLevi (Matrix.diagonal (A G).2), X⁆ := by
  let f := rightCompactFactor (p := p) (q := q)
  have hf (Y) : E (f Y) = (0, Y) := (E).apply_symm_apply _
  have hG : E G.val = ((K G).1.val, (K G).2.val) :=
    originalQuaternionicCompactCartanEquiv_val p q G
  have hd : (K G).2.val = SectionFour.symplecticLevi (Matrix.diagonal (A G).2) :=
    minusculeCartan_eq_levi (K G).2
  apply (E).injective
  calc
    E ⁅G.val, f X⁆ = ⁅E G.val, E (f X)⁆ := (E).map_lie _ _
    _ = ⁅E G.val, (0, X)⁆ := congrArg (fun Y ↦ ⁅E G.val, Y⁆) (hf X)
    _ = ⁅((K G).1.val, (K G).2.val), (0, X)⁆ :=
      congrArg (fun Y ↦ ⁅Y, (0, X)⁆) hG
    _ = (0, ⁅(K G).2.val, X⁆) := Prod.ext (lie_zero _) rfl
    _ = (0, ⁅SectionFour.symplecticLevi (Matrix.diagonal (A G).2), X⁆) :=
      Prod.ext rfl (congrArg (fun Y ↦ ⁅Y, X⁆) hd)
    _ = E (f _) := (hf _).symm

private theorem leftCompactFactor_diagonal (i : Fin p) :
    leftCompactFactor (p := p) (q := q) (minusculeDiagonal (Pi.single i 1)).val = (b (.inl i)).val := by
  apply (E).injective
  have hc := originalQuaternionicCompactCartanBasis_coordinates p q (.inl i)
  change (LinearEquiv.prodCongr minusculeCartanEquiv minusculeCartanEquiv)
    (K (b (.inl i))) = (Pi.single i 1, 0) at hc
  have ht : K (b (.inl i)) = (minusculeDiagonal (Pi.single i 1), 0) := by
    apply (LinearEquiv.prodCongr minusculeCartanEquiv minusculeCartanEquiv).injective
    simpa only [LinearEquiv.prodCongr_apply, minusculeCartanEquiv_diagonal, map_zero] using hc
  change E ((E).symm _) = E (b (.inl i)).val
  rw [LieEquiv.apply_symm_apply, originalQuaternionicCompactCartanEquiv_val p q (b (.inl i)), ht]
  rfl

private theorem rightCompactFactor_diagonal (i : Fin q) :
    rightCompactFactor (p := p) (q := q) (minusculeDiagonal (Pi.single i 1)).val = (b (.inr i)).val := by
  apply (E).injective
  have hc := originalQuaternionicCompactCartanBasis_coordinates p q (.inr i)
  change (LinearEquiv.prodCongr minusculeCartanEquiv minusculeCartanEquiv)
    (K (b (.inr i))) = (0, Pi.single i 1) at hc
  have ht : K (b (.inr i)) = (0, minusculeDiagonal (Pi.single i 1)) := by
    apply (LinearEquiv.prodCongr minusculeCartanEquiv minusculeCartanEquiv).injective
    simpa only [LinearEquiv.prodCongr_apply, minusculeCartanEquiv_diagonal, map_zero] using hc
  change E ((E).symm _) = E (b (.inr i)).val
  rw [LieEquiv.apply_symm_apply, originalQuaternionicCompactCartanEquiv_val p q (b (.inr i)), ht]
  rfl

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)

/-- The Cartan vector at a zero axis is the bracket of the two
opposite long-root vectors of the compact Levi. -/
theorem quaternionic_zero_coordinate_bracket (i : Fin p ⊕ Fin q)
    (hi : Sum.elim (A C.compactGrading).1 (A C.compactGrading).2 i = 0) :
    ∃ x y : (P).k, (x : ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) ∈ Q.l ∧
      (y : ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) ∈ Q.l ∧ ⁅x,y⁆ = (b i : (P).k) := by
  cases i with
  | inl i =>
    let G : originalQuaternionicCompactCartan p q := C.compactGrading
    exact symplectic_factor_bracket C (leftCompactFactor (p := p) (q := q)) (A G).1
      (leftCompactFactor_cartan G) i hi (b (.inl i)) (leftCompactFactor_diagonal i)
  | inr i =>
    let G : originalQuaternionicCompactCartan p q := C.compactGrading
    exact symplectic_factor_bracket C (rightCompactFactor (p := p) (q := q)) (A G).2
      (rightCompactFactor_cartan G) i hi (b (.inr i)) (rightCompactFactor_diagonal i)

/-- At a zero coordinate of the grading, the actual noncompact
 determinant weight vanishes on the original compact coordinate vector. -/
theorem quaternionic_noncompactShift_coordinate_zero (i : Fin p ⊕ Fin q)
    (hi : Sum.elim (A C.compactGrading).1 (A C.compactGrading).2 i = 0) :
    C.noncompactShift (b i) = 0 := by
  obtain ⟨x,y,hx,hy,he⟩ := quaternionic_zero_coordinate_bracket C i hi
  exact C.noncompactShift_eq_zero_of_bracket (b i) x y hx hy he

/-- The determinant weight vanishes on every compact Cartan direction
supported on the zero coordinates of the grading. -/
theorem quaternionic_noncompactShift_zero_of_support
    (T : (originalQuaternionicCompactWeightData p q).h)
    (hT : ∀ i : Fin p ⊕ Fin q,
      Sum.elim (A C.compactGrading).1 (A C.compactGrading).2 i ≠ 0 →
        (b).repr T i = 0) : C.noncompactShift T = 0 := by
  have he := congrArg C.noncompactShift ((b).sum_repr T)
  rw [map_sum] at he
  rw [← he]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  by_cases hi : Sum.elim (A C.compactGrading).1 (A C.compactGrading).2 i = 0
  · rw [quaternionic_noncompactShift_coordinate_zero C i hi, smul_zero]
  · rw [hT i hi, zero_smul]

/-- The cutoff grading is zero at the retained sites and one at all
exterior sites. -/
def quaternionicResidualGradingCoordinates (α : Weight p) (β : Weight q) :
    Fin p ⊕ Fin q → ℂ :=
  fun i ↦ if Sum.elim (site α) (site β) i ≤ 2 * zeroLength α + 1 then 0 else 1

/-- The residual compact Cartan is the span of the original coordinate
vectors whose sites are retained by the cutoff in Proposition 5.2. -/
def quaternionicResidualCartanSpan (α : Weight p) (β : Weight q) :
    Submodule ℂ (originalQuaternionicCompactCartan p q) :=
  Submodule.span ℂ {T | ∃ i : Fin p ⊕ Fin q,
    Sum.elim (site α) (site β) i ≤ 2 * zeroLength α + 1 ∧ T = b i}

/-- For every bottom-layer Cartan with the original residual cutoff
grading, the actual rational determinant weight is zero on the entire
residual compact Cartan. No vanishing weight is assumed. -/
theorem quaternionic_original_residual_shift_zero (α : Weight p) (β : Weight q)
    (hgrading : Sum.elim (A C.compactGrading).1 (A C.compactGrading).2 =
      quaternionicResidualGradingCoordinates α β)
    {T : (originalQuaternionicCompactWeightData p q).h}
    (hT : T ∈ quaternionicResidualCartanSpan α β) : C.noncompactShift T = 0 := by
  have hker : quaternionicResidualCartanSpan α β ≤ LinearMap.ker C.noncompactShift := by
    apply Submodule.span_le.mpr
    rintro U ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply quaternionic_noncompactShift_coordinate_zero C i
    rw [hgrading]
    exact if_pos hi
  exact LinearMap.mem_ker.mp (hker hT)

end ClassicalFPP.SectionFive
