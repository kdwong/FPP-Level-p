import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.BottomLayerApplications
import ClassicalFPP.SectionFourCharacterTwistTypes
import ClassicalFPP.SectionFourCharacterTwistForms

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Module
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
  {X : HC.{u} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)

local notation "Z" => I.selectedLevi h23

/-- The simultaneous signature inclusion transfers opposite signs when each
lowest compact type has a neighbour of the prescribed shifted weight. -/
theorem first_level_indefinite_of_shifted_lowest_of_exists_neighbor
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (b : (Z).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ₀ σ₁ : LeviCompactType B) (η₀ η₁ : C.Weight)
    (h₀ : C.IsLeviLowest (Z).inducing σ₀ ((Z).lowestWeight + (η₀ - I.weight)))
    (h₁ : σ₁.Occurs (Z).inducing.coaction)
    (h₁weight : C.IsLeviHighestWeight σ₁ ((Z).lowestWeight + (η₁ - I.weight)))
    (hdom₀ : C.compactDominant η₀)
    (hdom₁ : C.compactDominant η₁)
    (hneighbor : ∀ δ₀ : CompactType A₀, D.IsHighestWeight δ₀ η₀ →
      ∃ δ₁ : CompactType A₀, D.IsHighestWeight δ₁ η₁ ∧ D.IsNeighbor δ₀ δ₁)
    (u : σ₀.isotypic (Z).inducing.coaction) (v : σ₁.isotypic (Z).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨δ₀, hδ₀, hlow₀, _⟩ :=
    (Z).lowest_correspondence σ₀ ((Z).lowestWeight + (η₀ - I.weight)) h₀
  have hw : (Z).lowestWeight + (η₀ - I.weight) + C.noncompactShift = η₀ :=
    (add_right_comm _ _ _).trans
      ((congrArg (fun ξ : C.Weight ↦ ξ + (η₀ - I.weight))
        (Z).weight_shift.symm).trans (by abel))
  have hδ₀weight : D.IsHighestWeight δ₀ η₀ := hw ▸ hδ₀
  have hdom₀' : C.compactDominant (I.weight + (η₀ - I.weight)) := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hdom₀
  have hdom₁' : C.compactDominant (I.weight + (η₁ - I.weight)) := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hdom₁
  obtain ⟨c, hcnz, comparison⟩ := I.selectedLevi_signatures h23 H b hH hb
  obtain ⟨δ₁, hδ₁weight, hneigh⟩ := hneighbor δ₀ hδ₀weight
  have hδ₀' : D.IsHighestWeight δ₀ (I.weight + (η₀ - I.weight)) := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hδ₀weight
  have hδ₁ : D.IsHighestWeight δ₁ (I.weight + (η₁ - I.weight)) := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hδ₁weight
  obtain ⟨e₀, _⟩ := (comparison σ₀ (η₀ - I.weight) h₀.1 h₀.2.1 hdom₀').2 δ₀ hδ₀'
  obtain ⟨e₁, _⟩ := (comparison σ₁ (η₁ - I.weight) h₁ h₁weight hdom₁').2 δ₁ hδ₁
  let x : X.obj.V := (e₀.map u).val
  let y : X.obj.V := (e₁.map v).val
  have hx : x ∈ ABPTV.firstLevel ρP D X :=
    ABPTV.isotypic_le_firstLevel ρP X D hlow₀ (Or.inl rfl) (e₀.map u).property
  have hy : y ∈ ABPTV.firstLevel ρP D X :=
    ABPTV.isotypic_le_firstLevel ρP X D hlow₀
      (Or.inr hneigh) (e₁.map v).property
  have hxform : (H.toForm x x).re = c * (b.toForm u u).re := by
    change (H.toForm (e₀.map u : X.obj.V) (e₀.map u : X.obj.V)).re = _
    rw [e₀.form_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hyform : (H.toForm y y).re = c * (b.toForm v v).re := by
    change (H.toForm (e₁.map v : X.obj.V) (e₁.map v : X.obj.V)).re = _
    rw [e₁.form_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hxy : (H.toForm x x).re * (H.toForm y y).re < 0 := by
    rw [hxform, hyform, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hcnz) hopposite
  rcases mul_neg_iff.mp hxy with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact ⟨x, hx, y, hy, hp, hn⟩
  · exact ⟨y, hy, x, hx, hp, hn⟩

/-- The original assertion with a neighbour condition on every prescribed
pair is a direct consequence of the existential-neighbour assertion. -/
theorem first_level_indefinite_of_shifted_lowest
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (b : (Z).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ₀ σ₁ : LeviCompactType B) (η₀ η₁ : C.Weight)
    (h₀ : C.IsLeviLowest (Z).inducing σ₀ ((Z).lowestWeight + (η₀ - I.weight)))
    (h₁ : σ₁.Occurs (Z).inducing.coaction)
    (h₁weight : C.IsLeviHighestWeight σ₁ ((Z).lowestWeight + (η₁ - I.weight)))
    (hdom₀ : C.compactDominant η₀) (hdom₁ : C.compactDominant η₁)
    (hneighbor : ∀ δ₀ δ₁ : CompactType A₀,
      D.IsHighestWeight δ₀ η₀ → D.IsHighestWeight δ₁ η₁ → D.IsNeighbor δ₀ δ₁)
    (u : σ₀.isotypic (Z).inducing.coaction) (v : σ₁.isotypic (Z).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  have hdom₁' : C.compactDominant (I.weight + (η₁ - I.weight)) := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hdom₁
  obtain ⟨_, _, comparison⟩ := I.selectedLevi_signatures h23 H b hH hb
  obtain ⟨δ₁, hδ₁, _⟩ := (comparison σ₁ (η₁ - I.weight) h₁ h₁weight hdom₁').1
  have hw₁ : D.IsHighestWeight δ₁ η₁ := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hδ₁
  exact first_level_indefinite_of_shifted_lowest_of_exists_neighbor I h23 H hH b hb
    σ₀ σ₁ η₀ η₁ h₀ h₁ h₁weight hdom₀ hdom₁
    (fun δ₀ hδ₀ ↦ ⟨δ₁, hw₁, hneighbor δ₀ δ₁ hδ₀ hw₁⟩) u v hopposite

/-- The same application to a unitary character twist, with an arbitrary
lowest type in the selected Levi module. -/
theorem first_level_indefinite_of_shifted_character_twist
    (χ : PairCharacter Q.leviPair)
    (hχ : χ.IsUnitary (Q.leviPairConjugation C.realAdjoint))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (b : (pairCharacterTwist χ (Z).inducing).InvariantHermitianForm
      (Q.leviPairConjugation C.realAdjoint)) (hb : b.toForm.Nondegenerate)
    (σ₀ σ₁ : LeviCompactType B) (η₀ η₁ : C.Weight)
    (h₀ : C.IsLeviLowest (Z).inducing σ₀ ((Z).lowestWeight + (η₀ - I.weight)))
    (h₁ : (characterTwistLeviType χ.value σ₁).Occurs
      (pairCharacterTwist χ (Z).inducing).coaction)
    (h₁weight : C.IsLeviHighestWeight σ₁ ((Z).lowestWeight + (η₁ - I.weight)))
    (hdom₀ : C.compactDominant η₀) (hdom₁ : C.compactDominant η₁)
    (hneighbor : ∀ δ₀ δ₁ : CompactType A₀,
      D.IsHighestWeight δ₀ η₀ → D.IsHighestWeight δ₁ η₁ → D.IsNeighbor δ₀ δ₁)
    (u : (characterTwistLeviType χ.value σ₀).isotypic
      (pairCharacterTwist χ (Z).inducing).coaction)
    (v : (characterTwistLeviType χ.value σ₁).isotypic
      (pairCharacterTwist χ (Z).inducing).coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  let b₀ : (Z).LeviForm := pairCharacterUntwistForm χ
    (Q.leviPairConjugation C.realAdjoint) hχ (Z).inducing b
  have hU := characterTwistLeviType_isotypic χ.value σ₀ (Z).inducing.coaction
  have hT := characterTwistLeviType_isotypic χ.value σ₁ (Z).inducing.coaction
  let u₀ : σ₀.isotypic (Z).inducing.coaction :=
    ⟨u.val, by rw [← hU, ← pairCharacterTwist_coaction χ (Z).inducing]; exact u.property⟩
  let v₀ : σ₁.isotypic (Z).inducing.coaction :=
    ⟨v.val, by rw [← hT, ← pairCharacterTwist_coaction χ (Z).inducing]; exact v.property⟩
  rw [pairCharacterTwist_coaction] at h₁
  have hocc := (characterTwistLeviType_occurs_iff χ.value σ₁ (Z).inducing.coaction).mp h₁
  exact first_level_indefinite_of_shifted_lowest I h23 H hH b₀ hb σ₀ σ₁ η₀ η₁
    h₀ hocc h₁weight hdom₀ hdom₁ hneighbor u₀ v₀ hopposite

end ClassicalFPP.SectionFour
