import ClassicalFPP.SectionFiveQuaternionicOrdinaryTensorFactorAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientFunctional
import ClassicalFPP.SectionFiveQuaternionicSymmetricTensorIrreducible

/-! The existing nonzero coefficient separates the full original inducing representation. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
  quaternionicResidualOrdinaryFullCoefficientCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

section Abstract

variable {s : ℕ} (lam : Weight s)
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "D" => ⨁ _ : Fin s, a
local notation "W" => ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)

local instance coefficientTensorAddCommGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℂ

private theorem separates_of_tensor_factors
    {l V₀ : Type*} [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V₀] [Module ℂ V₀]
    (r : l →ₗ⁅ℂ⁆ Module.End ℂ V₀) (E : V₀ ≃ₗ[ℂ] W) (f : Module.Dual ℂ V₀)
    (hf : ∀ z, f z = quaternionicResidualFirstCoefficient lam (E z))
    (line : Fin s → a → l) (c : Fin s → a → ℂ)
    (hcoords : ∀ i X z, E (r (line i X) z) =
      quaternionicSymmetricTensorFactorLieAction lam i X (E z) + c i X • E z)
    (v : V₀) (hv : ∀ u : UniversalEnvelopingAlgebra ℂ l,
      f (UniversalEnvelopingAlgebra.lift ℂ r u v) = 0) : v = 0 := by
  classical
  let ρ := UniversalEnvelopingAlgebra.lift ℂ r
  let K : Submodule ℂ V₀ :=
    { carrier := {w | ∀ u, f (ρ u w) = 0}
      zero_mem' := by intro u; simp
      add_mem' := by
        intro w z hw hz u
        rw [map_add, map_add, hw u, hz u, zero_add]
      smul_mem' := by
        intro c w hw u
        rw [map_smul, map_smul, hw u, smul_zero] }
  have hK (Y : l) (w : V₀) (hw : w ∈ K) : r Y w ∈ K := by
    intro u
    have he := hw (u * UniversalEnvelopingAlgebra.ι ℂ Y)
    rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply] at he
    exact he
  let T := K.map E.toLinearMap
  have hfactor (i : Fin s) (X : a) (w : W) (hw : w ∈ T) :
      quaternionicSymmetricTensorFactorLieAction lam i X w ∈ T := by
    obtain ⟨z, hz, rfl⟩ := hw
    let Y := line i X
    have ha : E (r Y z) ∈ T := ⟨r Y z, hK Y z hz, rfl⟩
    have hc : c i X • E z ∈ T :=
      T.smul_mem _ ⟨z, hz, rfl⟩
    have he := hcoords i X z
    have hs := T.sub_mem ha hc
    rw [he, add_sub_cancel_right] at hs
    exact hs
  let d := quaternionicSymmetricTensorLieAction lam
  letI : LieRingModule D W := LieRingModule.compLieHom W d
  letI : LieModule ℂ D W := LieModule.compLieHom W d
  letI : LieModule.IsIrreducible ℂ D W := quaternionicSymmetricTensor_lieIrreducible lam
  have hstable (X : D) (w : W) (hw : w ∈ T) : d X w ∈ T := by
    induction X using DirectSum.induction_on with
    | zero => simpa only [map_zero, LinearMap.zero_apply] using T.zero_mem
    | of i X =>
      change quaternionicSymmetricTensorLieAction lam (DirectSum.of _ i X) w ∈ T
      rw [quaternionicSymmetricTensorLieAction_of]
      exact hfactor i X w hw
    | add X Y hX hY =>
      simpa only [map_add, LinearMap.add_apply] using T.add_mem hX hY
  let N : LieSubmodule ℂ D W :=
    { T with lie_mem := fun {X w} hw ↦ hstable X w hw }
  have hker (w : W) (hw : w ∈ T) : quaternionicResidualFirstCoefficient lam w = 0 := by
    obtain ⟨z, hz, rfl⟩ := hw
    have he := hz (1 : UniversalEnvelopingAlgebra ℂ l)
    change f (ρ 1 z) = 0 at he
    rw [map_one, Module.End.one_apply] at he
    exact (hf z).symm.trans he
  have hN : N = ⊥ := by
    rcases eq_bot_or_eq_top N with h | h
    · exact h
    · have hh : quaternionicResidualCoefficientHighest lam ∈ N := by rw [h]; trivial
      have he := hker _ hh
      rw [quaternionicResidualFirstCoefficient_highest] at he
      exact (one_ne_zero he).elim
  have hmem : E v ∈ N := ⟨v, hv, rfl⟩
  rw [hN, LieSubmodule.mem_bot] at hmem
  exact E.injective (hmem.trans E.map_zero.symm)

end Abstract

variable (s m : ℕ) (lam : Weight s)
local notation "L" => quaternionicResidualOrdinaryLevi s m (quaternionicResidualRegularParameters s)
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "C" => quaternionicResidualOrdinaryFullCoefficientCoordinates s m lam
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m
  (quaternionicResidualRegularParameters s)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)

/-- The enveloping translates of the prescribed nonzero Cartan
coefficient separate the entire normalized original inducing representation,
by the already proved independent tensor irreducibility. -/
theorem quaternionicOrdinaryFirstCoefficient_separates
    (x : Fin s → ℝ) (v : (Z).V) :
    let Z' := pairCharacterTwist (quaternionicResidualOrdinaryLeviParameters s m lam x) Z
    (∀ u : UniversalEnvelopingAlgebra ℂ L,
      quaternionicResidualOrdinaryFirstCoefficient s m lam
        (UniversalEnvelopingAlgebra.lift ℂ Z'.action u v) = 0) → v = 0 := by
  intro Z' hv
  exact separates_of_tensor_factors lam Z'.action C
    (quaternionicResidualOrdinaryFirstCoefficient s m lam) (fun _ ↦ rfl)
    (fun i X ↦ quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X))
    (fun i X ↦ (quaternionicResidualOrdinaryLeviParameters s m lam x).differential
      (quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)))
    (fun i X z ↦ quaternionicOrdinaryNormalizedCoefficientCoordinates_lineLift s m lam x i X z)
    v hv

end ClassicalFPP.SectionFive
