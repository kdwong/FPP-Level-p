import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowAdjoint
import AlgebraicFPP.PlaneSmallStabilizer
import AlgebraicFPP.PlaneCoarseFlags

/-! Restriction of the ambient orthogonal columns to the split centralizer. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 530000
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


local notation "Z₀" => SRV.elementCentralizer (F.H y)
local notation "d₀" => corestrictRationalComodule (v₁).toCoalgHom c

include W hd hc in
theorem central_columns :
    ColumnAction (splitLevi P (F.H y)) (F.L.comp (Z₀).incl) (d₀) := by
  constructor
  · intro D
    rw [deriv_pull,hd]
    rfl
  intro k X
  have hX : (atPoint k.ofConv (splitLevi P (F.H y)).adjoint X).val =
      atPoint ((pt (v₁)) k).ofConv P.adjoint X.val := by
    let := (splitLevi P (F.H y)).adjoint
    let := (compactPair P (v₁)).adjoint
    have e := (atPoint_natural k.ofConv (Z₀).incl.toLinearMap (F.levi_coact y) X).symm
    exact e.trans (SectionFour.pairCoordinate_corestrict_atPoint (v₁) P.adjoint k.ofConv _)
  have ht := PlaneRotation.adjoint ρ hc c F.L hd ((pt (v₁)) k) X.val
  have ho := (W.preserves_rows c hd ρ.separates hc ((pt (v₁)) k)).2
  change F.L (atPoint k.ofConv _ X).val = array _ _ * F.L X.val * _
  rw [hX,array_pull,←ht,Matrix.mul_assoc,mul_eq_one_comm.mp ho,Matrix.mul_one]

#print axioms central_columns
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
