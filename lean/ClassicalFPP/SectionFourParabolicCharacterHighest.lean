import ClassicalFPP.SectionFourPositiveCharacters
import ClassicalFPP.SectionFourCharacterTwistTypes

/-! Character twists preserve the highest vectors of an actual compact Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)

include C in
/-- The original compact Cartan lies in the actual Levi. -/
theorem parabolic_compactCartan_mem_levi (T : D.h) :
    ((T : P.k) : ℂ ⊗[ℝ] g₀) ∈ Q.l := by
  have hT : (C.includeCompact T : ℂ ⊗[ℝ] g₀) ∈ Q.l :=
    Q.cartan_le_levi (C.includeCompact T).property
  exact C.include_eq T ▸ hT

include C in
/-- A character of the actual Levi vanishes on its positive compact
tangent directions, provided the positive compact subalgebra lies in
the given parabolic. -/
theorem parabolicLeviCharacter_positive_eq_zero
    (hpos : positiveRootSubalgebra D.h D.positiveElement ≤ Q.q.comap P.k.incl)
    (χ : PairCharacter Q.leviPair) (Y : AlgebraicGroupLieAlgebra ℂ B)
    (hY : Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) :
    χ.differential (Q.leviPair.inclusion Y) = 0 := by
  let qK := Q.q.comap P.k.incl
  let incl : qK →ₗ⁅ℂ⁆ Q.q :=
    { toFun X := ⟨X.val.val, X.property⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl
      map_lie' := Subtype.ext rfl }
  let ψ := χ.differential.comp (Q.projection.comp incl)
  have hH : ((D.positiveElement : P.k)) ∈ qK :=
    Q.levi_le_parabolic (parabolic_compactCartan_mem_levi C D.positiveElement)
  obtain ⟨X, hX, he⟩ := hY
  have hz := lieCharacter_positiveRootSubalgebra_eq_zero D.h qK D.positiveElement
    hH ψ hpos ⟨X, hX⟩
  have hXY : incl ⟨X, hpos hX⟩ = LieSubalgebra.inclusion Q.levi_le_parabolic
      (Q.leviPair.inclusion Y) := by
    apply Subtype.ext
    exact he.trans (DFunLike.congr_fun Q.levi_inclusion Y).symm
  change χ.differential (Q.projection (incl ⟨X, hpos hX⟩)) = 0 at hz
  rw [hXY, Q.projection_levis] at hz
  exact hz

/-- The restriction of the actual pair character to the original compact Cartan. -/
def parabolicCharacterWeight (χ : PairCharacter Q.leviPair) : C.Weight :=
  χ.differential.toLinearMap.comp (Q.leviPair.inclusion.toLinearMap.comp C.tangent)

/-- A specified highest vector for the original compact Cartan and
the positive compact tangent directions of the actual Levi. -/
def ParabolicLeviHighestVector (τ : LeviCompactType B) (η : C.Weight)
    (v : Fin τ.dim → ℂ) : Prop :=
  v ≠ 0 ∧ (∀ T, LinearMap.tensorComponent (tangentFunctional B (C.tangent T))
    (τ.action.coact v) = η T • v) ∧
    ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
          LinearMap.tensorComponent (tangentFunctional B Y) (τ.action.coact v) = 0

/-- Differentiating the character twist adds exactly the character differential. -/
theorem parabolicCharacter_twist_tangent_action (χ : PairCharacter Q.leviPair)
    (τ : LeviCompactType B) (Y : AlgebraicGroupLieAlgebra ℂ B) (v : Fin τ.dim → ℂ) :
    LinearMap.tensorComponent (tangentFunctional B Y)
      ((characterTwistLeviType χ.value τ).action.coact v) =
    LinearMap.tensorComponent (tangentFunctional B Y) (τ.action.coact v) +
      χ.differential (Q.leviPair.inclusion Y) • v := by
  letI := τ.action
  have he := differential_twist χ.value Y v
  rw [TauCeti.Comodule.coactComponent_apply] at he
  exact he.trans (congrArg (fun z : ℂ ↦
    LinearMap.tensorComponent (tangentFunctional B Y) (τ.action.coact v) + z • v)
      (χ.tangent Y).symm)

private theorem same_highest_vector_twist_iff
    {V T N : Type*} [AddCommGroup V] [Module ℂ V]
    (a a' : N → V → V) (t : T → N) (p : N → Prop)
    (d : N → ℂ) (η κ : T → ℂ)
    (ha : ∀ Y v, a' Y v = a Y v + d Y • v)
    (ht : ∀ H, d (t H) = κ H) (hp : ∀ Y, p Y → d Y = 0) (v : V) :
    (v ≠ 0 ∧ (∀ H, a' (t H) v = (η H + κ H) • v) ∧
      ∀ Y, p Y → a' Y v = 0) ↔
    (v ≠ 0 ∧ (∀ H, a (t H) v = η H • v) ∧ ∀ Y, p Y → a Y v = 0) := by
  have he H : a' (t H) v = a (t H) v + κ H • v := by rw [ha, ht]
  have hn Y (hY : p Y) : a' Y v = a Y v := by rw [ha, hp Y hY, zero_smul, add_zero]
  constructor
  · rintro ⟨hv, hT, hN⟩
    refine ⟨hv, fun H ↦ ?_, fun Y hY ↦ (hn Y hY).symm.trans (hN Y hY)⟩
    exact add_right_cancel ((he H).symm.trans ((hT H).trans (add_smul _ _ _)))
  · rintro ⟨hv, hT, hN⟩
    refine ⟨hv, fun H ↦ ?_, fun Y hY ↦ (hn Y hY).trans (hN Y hY)⟩
    exact (he H).trans ((congrArg (fun w : V ↦ w + κ H • v) (hT H)).trans
      (add_smul _ _ _).symm)

/-- The same vector is highest before and after a character twist,
and its weight changes by the actual restricted differential. -/
theorem parabolicCharacter_highestVector_iff
    (hpos : positiveRootSubalgebra D.h D.positiveElement ≤ Q.q.comap P.k.incl)
    (χ : PairCharacter Q.leviPair) (τ : LeviCompactType B) (η : C.Weight)
    (v : Fin τ.dim → ℂ) :
    ParabolicLeviHighestVector C (characterTwistLeviType χ.value τ)
      (η + parabolicCharacterWeight C χ) v ↔
    ParabolicLeviHighestVector C τ η v := by
  exact same_highest_vector_twist_iff
    (fun Y v ↦ LinearMap.tensorComponent (tangentFunctional B Y) (τ.action.coact v))
    (fun Y v ↦ LinearMap.tensorComponent (tangentFunctional B Y)
      ((characterTwistLeviType χ.value τ).action.coact v))
    C.tangent
    (fun Y ↦ Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl)
    (fun Y ↦ χ.differential (Q.leviPair.inclusion Y)) η (parabolicCharacterWeight C χ)
    (parabolicCharacter_twist_tangent_action χ τ) (fun _ ↦ rfl)
    (fun Y hY ↦ parabolicLeviCharacter_positive_eq_zero C hpos χ Y hY) v

/-- Twisting gives the precise highest-weight correspondence on arbitrary
rational compact Levi types. -/
theorem parabolicCharacter_highestWeight_iff
    (hpos : positiveRootSubalgebra D.h D.positiveElement ≤ Q.q.comap P.k.incl)
    (χ : PairCharacter Q.leviPair) (τ : LeviCompactType B) (η : C.Weight) :
    C.IsLeviHighestWeight (characterTwistLeviType χ.value τ)
      (η + parabolicCharacterWeight C χ) ↔ C.IsLeviHighestWeight τ η := by
  change (∃ v, ParabolicLeviHighestVector C (characterTwistLeviType χ.value τ)
    (η + parabolicCharacterWeight C χ) v) ↔ ∃ v, ParabolicLeviHighestVector C τ η v
  exact exists_congr (fun v ↦ parabolicCharacter_highestVector_iff C hpos χ τ η v)

end ClassicalFPP.SectionFour
