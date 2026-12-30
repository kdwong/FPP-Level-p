import ClassicalFPP.SectionEightAffineDirections
import ClassicalFPP.SectionEightAxisSign
import AlgebraicFPP.InducingCoefficient
import AlgebraicFPP.InducingLinePolynomial

/-! The principal part of the inducing character on a real parameter line. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV
variable [R : P.pairCoordinates.Presentation]
  (M : Subgroup R.K) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (X : (Fin (r+1) → ℝ) → HC.{0} R.pair)
  (F : ∀ y, CharacterCoefficient R (X y))
  (hη : ∀ y k, (F y).character k = R.point k (η:ℂ ⊗[ℝ] A))
  (hF : ∀ y, (F y).InducingEvaluation M (C.splitParabolic hd)
    (fun Z ↦ splitExponent δ y (C.axial hd Z.val) + C.residualTrace hd t Z.val) (X y))
local notation "ζ" => (fun D ↦ tangentFunctional (ℂ ⊗[ℝ] A) D (η:ℂ ⊗[ℝ] A))
local notation "φ" => C.axisSection hd
local notation "B₀" => tracePair C.defining

/-- The factor two accounts for the two equal entries on each plane. -/
theorem scaled_direction (a : ℝ) :
    direction (C.axialDirection hd) (fun j ↦ ((2*a*x j:ℝ):ℂ)) =
      (a:ℂ) • (φ) (fun j ↦ (x j:ℂ)) := by
  rw [direction,C.axisSection_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [axialDirection,smul_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  ring

include T hδ hη hF in
theorem inducing_line :
    IsInducingLine P.inclusion (ζ) ((B₀) ((φ) (fun j ↦ (x j:ℂ))))
      (fun a ↦ (F (fun j ↦ 2*a*x j)).envelopingValue) := by
  constructor
  · intro u hu a
    exact (F _).envelopingValue_ideal η (hη _) u hu
  intro Y
  obtain ⟨Z,c,hZ,hc⟩ := C.affine_directions hd T hδ t (fun _ : Unit ↦ Y)
  have hh : (Z ()).val ∈ P.inclusion.range := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact (Z ()).property
  obtain ⟨D₁,hD⟩ := hh
  change P.inclusion D₁ = (Z ()).val at hD
  refine ⟨D₁,c () - C.determinantTrace t (Z ()).val,?_⟩
  intro a m
  let y (j : I) := 2*a*x j
  have hp := (F y).envelopingValue_powers (hF y) ⟨_,hZ ()⟩ m
  have ha := hc y ()
  rw [C.inducing_apply,C.scaled_direction hd x a,map_smul,LinearMap.smul_apply,smul_eq_mul] at ha
  rw [hD]
  exact hp.trans (congrArg (· ^ m) ha)

end ClassicalFPP.SectionEight.StarCoordinates
