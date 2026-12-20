import ClassicalFPP.SectionFourTrivialAssociatedParameters
import ClassicalFPP.SectionFourTrivialModularTrace

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule Representation WithConv CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} {J : Type} [Fintype J] (d : Fin n → ℝ) (l : J → ℝ)

local notation "G" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] K₀
local notation "P" => originalSymplecticCartanPair n
local notation "K" => WithConv (K₀ →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom K₀
local notation:max "ρ" c:arg => ((pointRepresentation c).comp κ)
local notation "q" => lemma47SplitParabolicMatrixLie (S := ℝ) d
local notation "qC" => lemma47OriginalSplitParabolicLie n d
local notation "L" => lemma47SplitLeviPair (n := n) d
local notation "N" => lemma47SplitNormalizedData (n := n) d
local notation:max "χ" t:arg => (lemma47SplitDeterminantParameters (n := n) d l t)

local notation:max "rT" Y:arg => lemma47SplitRealParabolicTangent d Y

theorem splitMixedCharacter_real_on_realTangent
    (t : J → ℂ) (ht : ∀ j, conj (t j) = t j) (Y : q) :
    conj ((χ t).differential (rT Y)) = (χ t).differential (rT Y) := by
  rw [lemma47SplitDeterminantParameters_differential]
  simp only [lemma47SplitProjectedFibreTrace_eq_sum, map_sum, map_mul, ht]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show (rT Y).val = (1 : ℂ) ⊗ₜ[ℝ] Y.val from rfl, symplecticComplexification_tmul]
  simp only [one_smul]
  change conj ((Y.val.val i.val i.val : ℝ) : ℂ) = (Y.val.val i.val i.val : ℂ)
  exact Complex.conj_ofReal _

theorem splitMixedCharacter_neg_differential (t : J → ℂ) (Y : qC) :
    (χ (-t)).differential Y = -(χ t).differential Y := by
  simp only [lemma47SplitDeterminantParameters_differential, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem splitMixedPairing_trace_of_two_shifts
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (A₀ : Module.End ℂ U)
    (x y : U) (T : ℝ) (c : ℂ) (hc : conj c = c)
    (hskew : b (A₀ x) y + b x (A₀ y) = 0) :
    b (A₀ x + ((T / 2 : ℝ) - c) • x) y +
      b x (A₀ y + ((T / 2 : ℝ) + c) • y) = (T : ℂ) * b x y := by
  let r : ℂ := ((T / 2 : ℝ) : ℂ)
  change b (A₀ x + (r - c) • x) y + b x (A₀ y + (r + c) • y) = (T : ℂ) * b x y
  have hr : conj r = r := Complex.conj_ofReal _
  have hDifference : conj (r - c) = r - c :=
    (map_sub (starRingEnd ℂ) r c).trans (congrArg₂ (· - ·) hr hc)
  simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
    hDifference, RingHom.id_apply, id_eq, smul_eq_mul]
  rw [add_add_add_comm, hskew, zero_add]
  have hTotal : r + r = (T : ℂ) := by
    change ((T / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) = (T : ℂ)
    rw [← Complex.ofReal_add]
    exact congrArg Complex.ofReal (by ring)
  calc
    _ = (r + r) * b x y := by ring
    _ = _ := congrArg (fun scalar : ℂ ↦ scalar * b x y) hTotal

end ClassicalFPP.SectionFour
