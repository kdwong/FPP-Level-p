import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOffColumns
import AlgebraicFPP.PlaneStationaryTrace
import AlgebraicFPP.PlaneSmallStabilizer
import AlgebraicFPP.PlaneFactorDiagonal
import AlgebraicFPP.PlaneLinearSummand

/-! Triviality of the relative modular character on all the positive linear blocks. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ D, deriv c D = F.L (P.inclusion D))

variable [ρ : P.pairCoordinates.Presentation]
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)


variable {n : ℕ} (b : Fin n ↪ Fin r)
    {y : Fin r → ℝ} (hy : ∀ i, 0 ≤ y i) (hb : ∀ i, i ∈ Set.range b ↔ 0 < y i)
local notation "ι" => Fin n × Bool
local notation "U₁" => (S.onList b).pair
local notation "B₁" => rationalStabilizerCoordinate P.adjoint (F.H y)
local notation "v₁" => rationalStabilizerRestriction P.adjoint (F.H y)
local notation "M₁" => planeDiagonal (y ∘ b)
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

variable {z : Fin r → ℝ} (hz : ∀ i, i ∉ Set.range b → z i = 0)
local notation "B₀" => rationalStabilizerCoordinate P.adjoint (F.H z)
local notation "v₀" => rationalStabilizerRestriction P.adjoint (F.H z)


open ParityTensor


variable {x : Fin r → ℝ} (e : ∀ i, x (b i) = z (b i))
local notation "R₁" => W.linearSummand S b hy hb
local notation "ℓ" => SRV.elementCentralizer (F.H z)

include W e in
theorem off_bracket (Y : G) (h : ⁅F.H z,Y⁆ = 0)
    (X : Matrix (ι) (ι) ℂ) (he : F.L Y = (U₁).frame.gl X) :
    ⁅F.H x,Y⁆ = 0 := by
  have hw : R.grade x - R.grade z ∈ skewAdjointMatricesLieSubalgebra Q := by
    apply (W.range _).mp
    exact ⟨F.H x - F.H z,by rw [map_sub,W.grade,W.grade]⟩
  obtain ⟨h₁,h₂⟩ := S.off_columns b x z e
  have h₃ := (U₁).frame.orthogonal_to hw h₁ h₂ X
  rw [lie_sub,sub_eq_zero,← he,← W.grade z,← W.grade x,← F.L.map_lie,← F.L.map_lie] at h₃
  rw [←lie_skew Y (F.H z),h,neg_zero] at h₃
  rw [←lie_skew (F.H x) Y,F.faithful h₃,neg_zero]

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {M : GKCoordinates B V} [M.Presentation]
    [(splitLevi P (F.H z)).Presentation]
    {J₀ : NormalizedData (splitLevi P (F.H z)) M}
    {i : V →ₗ⁅ℂ⁆ SRV.elementCentralizer (F.H z)}

include e in
theorem stationary_trace (H : ℓ) (he : H.val = F.H x)
    (T : Graded J₀ H i) (h : (ℓ) ≤ SRV.elementCentralizer (F.H y))
    (X : ℓ) (Z : SRV.elementCentralizer (M₁))
    (he' : LieSubalgebra.inclusion h X = (R₁).embed Z) :
    ∃ t : J₀.parabolicData.parabolic, t.val = X ∧ J₀.halfDensity.differential t = 0 ∧
      i (J₀.parabolicData.projection t) = X := by
  have h₀ (Z' : SRV.elementCentralizer (M₁)) (Y : ℓ)
      (ht : LieSubalgebra.inclusion h Y = (R₁).embed Z') : ⁅H,Y⁆ = 0 := by
    apply Subtype.ext
    change ⁅H.val,Y.val⁆ = 0
    rw [he]
    apply W.off_bracket S b e _ Y.property Z'.val
    have ha : Y.val = ((R₁).embed Z').val := congrArg Subtype.val ht
    rw [ha]
    exact W.summand_map S b hy hb Z'
  apply T.zero_on_ideal X (h₀ _ X he')
  intro Y
  apply h₀ ⁅Z,(R₁).fst (LieSubalgebra.inclusion h Y)⁆
  rw [LieHom.map_lie,he',DirectFactor.bracket]

include W hd hc e in
theorem stationary_compact (v : Gp (B₀)) (X : Matrix (ι) (ι) ℂ)
    (he : array c ((pt (v₀)) v) = (U₁).along X) :
    ∃ w, pointPullback (rationalStabilizerRestriction P.adjoint (F.H x)) w = (pt (v₀)) v := by
  have hk := (W.preserves_rows c hd ρ.separates hc ((pt (v₀)) v)).2
  apply (fixes_iff ρ hc c F.L hd F.faithful _ _ hk).mpr
  have hu := (fixes_iff ρ hc c F.L hd F.faithful (F.H z) _ hk).mp ⟨v,rfl⟩
  obtain ⟨h₁,h₂⟩ := S.off_columns b x z e
  have ha := (U₁).along_off h₁ h₂ X
  rw [sub_lie,←he,←W.grade,←W.grade,hu,sub_zero] at ha
  exact ha

#print axioms stationary_trace
#print axioms stationary_compact
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
