import ClassicalFPP.SectionEightDeterminantSeriesScalar
import ClassicalFPP.SectionEightDeterminantParity
import AlgebraicFPP.CompactPeriodScalar

/-! The compact periods determine the parity of every type in the ordinary series. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV OrdinaryGrading Langlands.LinearAlgebraicGroups
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u₀" => rationalStabilizerRestriction P.adjoint H
local notation "L₀" => splitLevi P H
local notation "h₁" => C.real_splitElement hd hr
local notation "h₂" => C.splitElement_theta hd
local notation "N" => splitInduction P H K hP h₁ h₂
local notation "Q" => OrdinaryInduction.NormalizedData.parabolicData (N)
local notation "p₀" => (fun a : (B) →ₐ[ℂ] ℂ ↦ a)
local notation "A₁" => ℂ ⊗[ℝ] A
variable {μ : CompactType A} {t : ℤ} {x : Fin (r+1) → ℝ}
  {S : Representations.{0} P.pairCoordinates}

include T hδ hK in
/-- All compact highest weights of the ordinary series belong to the
coset of the determinant weight modulo the integral lattice. -/
theorem determinant_series_parity (hD : D.HasKillingNorm)
    (hS : C.IsDeterminantSeries hd K hP hr t x μ S) (ho : μ.Occurs S.coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {τ : CompactType A} {ν : Module.Dual ℂ D.h} (hτ : τ.Occurs S.coaction)
    (hν : D.IsHighestWeight τ ν) :
    ∃ m : Fin n → ℤ, Antitone m ∧ (∀ i, m i % 2 = t % 2) ∧ ν = C.weight m := by
  have step (i : Fin n) :
      ∃ a : ℤ, ν (C.axes i) = C.weight (fun _ ↦ t) (C.axes i) + 1 * (a:ℂ) := by
    apply CartanPair.integral_difference_of_period
    have hs := C.compact_axis_integral i
    exact C.determinant_series_scalar hd T hδ K hP hr hS ho hτ
      (P.compactPeriod (C.axes i).val) (P.compactPeriod_adjoint _ hs _) _ _
      (P.compactPeriod_scalar K.algebraicPoints hK hw (C.axes i) hs)
      (P.compactPeriod_scalar K.algebraicPoints hK hν (C.axes i) hs)
  choose k hk using step
  let m (i : Fin n) := t + 2 * k i
  have he : ν = C.weight m := by
    apply C.axes.ext
    intro i
    rw [hk,C.weight_axes,C.weight_axes]
    unfold m
    push_cast
    ring
  refine ⟨m,?_,fun i ↦ by unfold m; omega,he⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨α,hα,hc⟩ := C.coroot_axes h
  obtain ⟨a,ha⟩ := hν.coroot_nat hD α hα
  rw [hc,map_sub,he,C.weight_axes,C.weight_axes] at ha
  have hh : (m i : ℂ) - m j = 2*(a:ℂ) := by linear_combination 2 * ha
  have ha' : m i - m j = 2*(a:ℤ) := by exact_mod_cast hh
  omega

end StarCoordinates

end ClassicalFPP.SectionEight
