import ClassicalFPP.CoinducedLowestGrading
import ClassicalFPP.FixedEnvelopingLieRestriction

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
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
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)
local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
set_option hygiene false in
local notation "Y" => Q.normalizedCoinduced.{u, u, u} Z
local notation "ε" => Q.normalizedCoinductionCounit Z
local notation "j" =>
  compactLieInducedGenerator Q.oppositeParabolic ((L).action.comp Q.oppositeLeviProjection)
local notation "η" => Q.normalizedOppositeToCoinduced Z

/-- Evaluation on an inducing generator after multiplication by an arbitrary
element of the ambient enveloping algebra is the relative PBW coefficient. -/
theorem normalizedCoinductionCounit_act_generator (a : U 𝔤) (z : Z.V) :
    ε ((ρ Y) a (linearMap η (j z))) = (ρ L) (Q.envelopingProjection a) z := by
  have he := enveloping_action_natural (linearMap η) (morphism_intertwines η).1 a (j z)
  refine (congrArg (ε) he.symm).trans ?_
  refine (LinearMap.congr_fun (Q.normalizedOppositeToCoinduced_counit Z)
    ((ρ I) a (j z))).trans ?_
  let M := compactLieInducedModule Q.oppositeParabolic
    ((L).action.comp Q.oppositeLeviProjection)
  let m : U 𝔤 →ₐ[ℂ] Module.End ℂ M := Algebra.lsmul ℂ ℂ M
  have hact : (ρ I) = m := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change (ρ I) (UniversalEnvelopingAlgebra.ι ℂ x) = (I).action x
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ (I).action x
  let z₀ : (L).V := z
  let N := compactLieInductionRelations Q.oppositeParabolic
    ((L).action.comp Q.oppositeLeviProjection)
  let w : U 𝔤 ⊗[ℂ] (L).V := (1 : U 𝔤) ⊗ₜ[ℂ] z₀
  have hw : a • w = a ⊗ₜ[ℂ] z₀ :=
    (TensorProduct.smul_tmul' a (1 : U 𝔤) z₀).trans
      (congrArg (fun b : U 𝔤 ↦ b ⊗ₜ[ℂ] z₀) (mul_one a))
  calc
    Q.comparisonCounit L ((ρ I) a (j z)) =
        Q.comparisonCounit L (a • N.mkQ w) :=
      congrArg (fun f : U 𝔤 →ₐ[ℂ] Module.End ℂ M ↦
        Q.comparisonCounit L (f a (N.mkQ w))) hact
    _ = Q.comparisonCounit L (N.mkQ (a • w)) :=
      congrArg (Q.comparisonCounit L) (N.mkQ.map_smul a w).symm
    _ = Q.comparisonCounit L (N.mkQ (a ⊗ₜ[ℂ] z₀)) :=
      congrArg (fun b : U 𝔤 ⊗[ℂ] (L).V ↦ Q.comparisonCounit L (N.mkQ b)) hw
    _ = _ := (Q.comparisonCounit_mk L _).trans (Q.envelopingCoefficient_tmul L a z₀)

/-- On the lowest eigenspace, the counit after any enveloping action factors
through the relative PBW projection. -/
theorem normalizedCoinductionCounit_act_lowest
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ z, (L).action Q.gradingInLevi z = s • z)
    (a : U 𝔤) (y : (Y).V) (hy : (Y).action (Q.grading : 𝔤) y = s • y) :
    ε ((ρ Y) a y) = (ρ L) (Q.envelopingProjection a) (ε y) := by
  letI : TauCeti.Comodule ℂ B (Y).V := (Y).coaction
  have hA : (Y).action (Q.grading : 𝔤) = coactComponent (tangentFunctional B t) :=
    ht ▸ (Y).differential t
  have hy' : y ∈ Module.End.eigenspace (coactComponent (tangentFunctional B t)) s := by
    apply Module.End.mem_eigenspace_iff.mpr
    exact (LinearMap.congr_fun hA y).symm.trans hy
  have hgen := (Q.normalizedCoinduced_lowest_grading Z t ht s hs).2.2 s le_rfl y hy'
  exact (congrArg (fun v ↦ ε ((ρ Y) a v)) hgen).symm.trans
    (Q.normalizedCoinductionCounit_act_generator Z a (ε y))

/-- An intertwining map from a diagonalisable coefficient whose real
grading is at most the inducing grading factors through the inducing
generators. The factorization is given by the normalized counit. -/
theorem normalizedCoinduced_factor_lowest_of_grading_bound
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ z, (L).action Q.gradingInLevi z = s • z)
    (A : Module.End ℂ V) (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤)
    (hbound : ∀ a : ℂ, s.re < a.re → A.eigenspace a = ⊥)
    (f : V →ₗ[ℂ] (Y).V) (hf : ∀ v, f (A v) = (Y).action (Q.grading : 𝔤) (f v)) :
    f = (linearMap η).comp ((j).comp ((ε).comp f)) := by
  letI : TauCeti.Comodule ℂ B (Y).V := (Y).coaction
  have hact : (Y).action (Q.grading : 𝔤) = coactComponent (tangentFunctional B t) :=
    ht ▸ (Y).differential t
  let D := (linearMap η).comp ((j).comp ((ε).comp f)) - f
  have hker : (⊤ : Submodule ℂ V) ≤ LinearMap.ker D := by
    rw [← hA]
    apply iSup_le
    intro a v hv
    by_cases ha : s.re < a.re
    · rw [hbound a ha] at hv
      rw [(Submodule.mem_bot ℂ).mp hv]
      exact (LinearMap.ker D).zero_mem
    · have hg : f v ∈ Module.End.eigenspace (coactComponent (tangentFunctional B t)) a := by
        apply Module.End.mem_eigenspace_iff.mpr
        calc
          _ = (Y).action (Q.grading : 𝔤) (f v) := (LinearMap.congr_fun hact (f v)).symm
          _ = f (a • v) := (hf v).symm.trans (congrArg f (Module.End.mem_eigenspace_iff.mp hv))
          _ = _ := f.map_smul a v
      have h := (Q.normalizedCoinduced_lowest_grading Z t ht s hs).2.2 a
        (le_of_not_gt ha) (f v) hg
      apply LinearMap.mem_ker.mpr
      exact sub_eq_zero.mpr h
  apply LinearMap.ext
  intro v
  exact (sub_eq_zero.mp (LinearMap.mem_ker.mp (hker (Submodule.mem_top : v ∈ ⊤)))).symm

variable {T₀ T₁ W₀ : Type u}
  [AddCommGroup T₀] [Module ℂ T₀] [AddCommGroup T₁] [Module ℂ T₁]
  [AddCommGroup W₀] [Module ℂ W₀]

/-- Let the values of a linear map from a compact coefficient space lie in
the lowest eigenspace, and let that map factor through a specified quotient.
Applying a tensor-valued enveloping operator and taking the normalized
counit commutes with projecting its enveloping factor and its compact
coefficient factor. -/
theorem normalizedCoinductionCounit_crossCoefficient
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ z, (L).action Q.gradingInLevi z = s • z)
    (p : T₀ →ₗ[ℂ] W₀) (f : W₀ →ₗ[ℂ] (Y).V)
    (hf : ∀ w, (Y).action (Q.grading : 𝔤) (f w) = s • f w)
    (D : T₁ →ₗ[ℂ] U 𝔤 ⊗[ℂ] T₀) :
    (ε).comp ((TensorProduct.lift (ρ Y).toLinearMap).comp
      ((TensorProduct.map LinearMap.id (f.comp p)).comp D)) =
    (TensorProduct.lift (ρ L).toLinearMap).comp
      ((TensorProduct.map LinearMap.id ((ε).comp f)).comp
        ((TensorProduct.map Q.envelopingProjection p).comp D)) := by
  have h : (ε).comp ((TensorProduct.lift (ρ Y).toLinearMap).comp
        (TensorProduct.map LinearMap.id (f.comp p))) =
      (TensorProduct.lift (ρ L).toLinearMap).comp
        ((TensorProduct.map LinearMap.id ((ε).comp f)).comp
          (TensorProduct.map Q.envelopingProjection p)) := by
    apply TensorProduct.ext'
    intro a x
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lift.tmul, AlgHom.toLinearMap_apply]
    exact Q.normalizedCoinductionCounit_act_lowest Z t ht s hs a (f (p x)) (hf (p x))
  exact LinearMap.ext (fun x ↦ LinearMap.congr_fun h (D x))

end ClassicalFPP.ProperThetaStableParabolic
