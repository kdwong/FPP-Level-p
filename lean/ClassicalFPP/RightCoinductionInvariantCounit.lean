import ClassicalFPP.InvariantEnvelopingProjection
import ClassicalFPP.RightCohomologicalFunctor

noncomputable section

set_option quotPrecheck false

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.l.incl
set_option hygiene false in
local notation "X" => Q.normalizedCoinduced.{u, u, u} Z
local notation "ε" => Q.normalizedCoinductionCounit Z
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ (X).action
local notation "σ" => UniversalEnvelopingAlgebra.lift ℂ Z.action
local notation "δ" => Q.envelopingDeterminantTranslation

/-- Evaluation of the normalized coinduced module kills the positive
nilradical action on the coefficient. -/
theorem normalizedCoinductionCounit_radical (x : Q.u) (v : (X).V) :
    ε (ρ (ι (x : 𝔤)) v) = 0 := by
  let y : Q.q := ⟨x, Q.radical_le_parabolic x.property⟩
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change ε ((X).action (Q.q.incl y) v) = 0
  refine ((Q.normalizedCoinductionCounit_intertwines Z).1 y v).trans ?_
  change Q.leviDeterminantTwist Z.action (Q.projection y) (ε v) = 0
  rw [(Q.projection_kernel y).mpr x.property, map_zero, LinearMap.zero_apply]

private theorem normalizedCoinductionCounit_radicalRightIdeal (a : U 𝔤)
    (ha : a ∈ ParabolicPBW.radicalRightIdeal Q) (v : (X).V) :
    ε (ρ a v) = 0 := by
  have h : ParabolicPBW.radicalRightIdeal Q ≤
      LinearMap.ker ((ε).comp ((LinearMap.applyₗ (R := ℂ) (M₂ := (X).V) v).comp (ρ).toLinearMap)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, b, rfl⟩
    change ε (ρ (ι (x : 𝔤) * b) v) = 0
    rw [map_mul, Module.End.mul_apply]
    exact Q.normalizedCoinductionCounit_radical Z x (ρ b v)
  exact h ha

/-- The Levi action on the normalized right inducing counit is
translated by the differential of the positive nilradical determinant. -/
theorem normalizedCoinductionCounit_leviEnveloping (a : U Q.l) (v : (X).V) :
    ε (ρ (inc a) v) = σ (δ a) (ε v) := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» x =>
    let y := LieSubalgebra.inclusion Q.levi_le_parabolic x
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
    change ε ((X).action (Q.q.incl y) v) = _
    refine ((Q.normalizedCoinductionCounit_intertwines Z).1 y v).trans ?_
    rw [envelopingDeterminantTranslation_ι, map_add, (σ).commutes,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    change Q.leviDeterminantTwist Z.action (Q.projection y) (ε v) =
      Z.action x (ε v) + Q.determinantTrace x • ε v
    rw [show Q.projection y = x from Q.projection_levis x, Q.leviDeterminantTwist_apply] <;> rfl
  | algebraMap c =>
    rw [(inc).commutes, (ρ).commutes, (δ).commutes, (σ).commutes]
    change ε (c • v) = c • ε v
    exact (ε).map_smul c v
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]

/-- The normalized coinduction counit intertwines the invariant
enveloping action with the determinant-translated relative projection. -/
theorem normalizedCoinductionCounit_cohomologicalProjection
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (a : fixedEnvelopingSubalgebra P.adjoint P.preservesBracket) (v : (X).V) :
    ε (ρ a.val v) =
      σ (Q.cohomologicalFixedEnvelopingProjection hA hB hc a).val (ε v) := by
  change ε (ρ a.val v) = σ (δ (Q.envelopingProjection a.val)) (ε v)
  rw [← Q.normalizedCoinductionCounit_leviEnveloping]
  apply sub_eq_zero.mp
  rw [← map_sub ε, ← LinearMap.sub_apply, ← map_sub ρ]
  exact Q.normalizedCoinductionCounit_radicalRightIdeal Z _
    (ParabolicPBW.gradingCentralizer_projection_congruence Q a.val
      (Q.fixedEnveloping_commutes_grading hA a)) v

end ClassicalFPP.ProperThetaStableParabolic
