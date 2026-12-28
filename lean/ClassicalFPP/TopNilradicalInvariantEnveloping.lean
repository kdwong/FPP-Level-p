import ClassicalFPP.ActionCoinvariantDual
import ClassicalFPP.InvariantEnvelopingProjection
import ClassicalFPP.NilradicalLeviCohomologyCharacter
import ClassicalFPP.TopCoinvariantCoboundaries

noncomputable section

set_option quotPrecheck false

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ X.action
local notation "ρu" => (X.action.comp Q.u.incl).toLinearMap
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.l.incl
local notation "m" => Module.finrank ℂ Q.u
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "E" => Q.nilradicalCochainEval hB X m
local notation "σ" => UniversalEnvelopingAlgebra.lift ℂ ((J).term m).action
local notation "δ" => Q.envelopingDeterminantTranslation
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket
local notation "p" => (actionCoinvariantRelations ρu).mkQ

/-- The trace translation of the action on top nilradical cochains acts
on their values by the restriction of the ambient enveloping action. -/
theorem topNilradicalCochainEval_determinantTranslation (a : U Q.l)
    (z : ((J).term m).V) (w : Fin m → Q.u) :
    E (σ (δ a) z) w = ρ (inc a) (E z w) := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing z with
  | «ι» x =>
    rw [envelopingDeterminantTranslation_ι, map_add, (σ).commutes,
      UniversalEnvelopingAlgebra.lift_ι_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    change E (((J).term m).action x z + Q.determinantTrace x • z) w = _
    rw [map_add, map_smul, AlternatingMap.add_apply, AlternatingMap.smul_apply,
      Q.nilradicalCochainEval_action]
    let D : Module.End ℂ Q.u := (Q.radicalLeviModule hB).action x
    have ht : LinearMap.trace ℂ Q.u D = Q.determinantTrace x := rfl
    change X.action (Q.l.incl x) (E z w) - argumentAction D m (E z) w +
        Q.determinantTrace x • E z w = _
    rw [argumentAction_top rfl D (E z), ht, AlternatingMap.smul_apply, sub_add_cancel]
  | algebraMap c =>
    rw [(δ).commutes, (σ).commutes, (inc).commutes, (ρ).commutes]
    change E (c • z) w = c • E z w
    rw [map_smul, AlternatingMap.smul_apply]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, AlternatingMap.add_apply, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]

omit hB in
private theorem ambient_action_radicalRightIdeal (a : U 𝔤)
    (ha : a ∈ ParabolicPBW.radicalRightIdeal Q) (v : X.V) :
    p (ρ a v) = 0 := by
  have hspan : ParabolicPBW.radicalRightIdeal Q ≤
      LinearMap.ker ((p).comp ((LinearMap.applyₗ (R := ℂ) (M₂ := X.V) v).comp (ρ).toLinearMap)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, b, rfl⟩
    change p (ρ (ι (x : 𝔤) * b) v) = 0
    rw [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    let w : X.V := ρu x (ρ b v)
    change p w = 0
    have hmem : w ∈ actionCoinvariantRelations ρu :=
      (le_iSup (fun y : Q.u ↦ LinearMap.range (ρu y)) x) ⟨ρ b v, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (actionCoinvariantRelations ρu)).mpr hmem
  exact hspan ha

/-- Modulo nilradical images, the Levi action through the relative
Harish–Chandra projection agrees on top cochains with ambient
coefficientwise action by a compact-invariant operator. -/
theorem topNilradicalCochain_cohomologicalProjection
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (a : K) (z : ((J).term m).V) (w : Fin m → Q.u) :
    p (E (σ (Q.cohomologicalFixedEnvelopingProjection hA hB hconn a).val z) w) =
      p (ρ a.val (E z w)) := by
  change p (E (σ (δ (Q.envelopingProjection a.val)) z) w) = _
  rw [Q.topNilradicalCochainEval_determinantTranslation]
  apply (sub_eq_zero.mp ?_).symm
  rw [← map_sub p, ← LinearMap.sub_apply, ← map_sub ρ]
  exact Q.ambient_action_radicalRightIdeal X _
    (ParabolicPBW.gradingCentralizer_projection_congruence Q a.val
      (Q.fixedEnveloping_commutes_grading hA a)) (E z w)

/-- In total top degree the two operators differ by an actual
nilradical coboundary. -/
theorem topNilradicalCochain_cohomologicalProjection_sub_mem_range
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (a : K) {n : ℕ} (hn : m = n + 1) (z : ((J).term m).V) :
    (E (σ (Q.cohomologicalFixedEnvelopingProjection hA hB hconn a).val z) -
      (ρ a.val).compAlternatingMap (E z)).domDomCongr (finCongr hn) ∈
        LinearMap.range (differential ρu (LieAlgebra.ad ℂ Q.u).toLinearMap n) := by
  have ht (x : Q.u) : LinearMap.trace ℂ Q.u (LieAlgebra.ad ℂ Q.u x) = 0 := by
    let j : Q.u →ₗ⁅ℂ⁆ Q.q := LieSubalgebra.inclusion Q.radical_le_parabolic
    have hj : LieAlgebra.ad ℂ Q.u x = Q.radicalAction (j x) := by
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      exact (Q.radical_lie (j x) y).symm
    rw [hj, Q.trace_radicalAction_eq_zero (j x) x.property]
  rw [range_differential_top_eq_ker_coinvariants ρu (LieAlgebra.ad ℂ Q.u).toLinearMap
    (fun x y ↦ (lie_skew y x).symm) ht hn]
  change (p).compAlternatingMap ((E (σ (Q.cohomologicalFixedEnvelopingProjection hA hB hconn a).val z) -
    (ρ a.val).compAlternatingMap (E z)).domDomCongr (finCongr hn)) = 0
  apply AlternatingMap.ext
  intro w
  change p (E (σ (Q.cohomologicalFixedEnvelopingProjection hA hB hconn a).val z)
      (w ∘ finCongr hn) - ρ a.val (E z (w ∘ finCongr hn))) = 0
  rw [map_sub, Q.topNilradicalCochain_cohomologicalProjection hB X hA hconn, sub_self]

end ClassicalFPP.ProperThetaStableParabolic
