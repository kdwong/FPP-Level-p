import ClassicalFPP.SectionEightInducingParameterLine
import ClassicalFPP.SectionEightOrdinaryInfinitesimal
import ClassicalFPP.SectionEightAxisRegular
import ClassicalFPP.SectionEightDefiningTraceForm
import AlgebraicFPP.InducingSeparation
import AlgebraicFPP.CharacterCentralVanishing
import AlgebraicFPP.CartanCharacterReduction

/-! Central character relations forced by the occurrence of the determinant line. -/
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
variable (hK : ∀ a₁ : ℂ ⊗[ℝ] A, a₁ * a₁ = a₁ → a₁ = 0 ∨ a₁ = 1)
  (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
local notation "Z₀" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (𝔤))
local notation "χ₀" y:arg => T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd t y)

include hδ hη hF hK hred in
theorem inducing_central_vanishing {Y : HC.{0} R.pair}
    (v : Y.obj.V) (hv : v ≠ 0)
    (he : ∀ k, Y.obj.compactAction k v = R.point k (η:ℂ ⊗[ℝ] A) • v)
    {χ : (Z₀) →ₐ[ℂ] ℂ} (hχ : HasInfinitesimalCharacter Y.obj.lieAction χ)
    (u : Z₀) (hu : ∀ y, (χ₀ y) u = 0) : χ u = 0 := by
  have hp : IsCompl P.p P.inclusion.range.toSubmodule := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact P.isCompl_k_p.symm
  have ho (V : 𝔤) (hV : V ∈ P.p) (d : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
      (B₀) V (P.inclusion d) = 0 := by
    refine C.defining_trace_orthogonal V hV ⟨P.inclusion d,?_⟩
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨d,rfl⟩
  have hsp := character_ideal_splits (P := P.pairCoordinates) (ζ)
    (tangent_groupLike_conjugate η) hred
  apply central_vanishing (X := Y) η v hv he hχ
  refine inducing_separation P.inclusion (ζ) P.p hp (B₀) C.defining_trace_nondegenerate
    C.defining_trace_bracket (tracePair_symm L) ho (φ) (C.axisSection_mem hd)
    (cartan_noncompact_stable P) (fun j ↦ ((r+1:ℕ):ℂ) - j.val) (C.axis_regular hd T hδ)
    hsp u.val (fun d ↦ Subalgebra.mem_center_iff.mp u.property _) ?_
  intro y
  refine ⟨_,C.inducing_line hd T hδ t y M η X F hη hF,?_⟩
  intro a
  let w (j : I) := 2*a*y j
  have hw := T.ordinary_infinitesimal_character hd hδ t w hK (hF w)
  exact ((F w).envelopingValue_center hw u).trans (hu w)

end ClassicalFPP.SectionEight.StarCoordinates
