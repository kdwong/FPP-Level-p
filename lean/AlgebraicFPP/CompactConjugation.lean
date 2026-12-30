import AlgebraicFPP.CartanTwistedSimple
import AlgebraicFPP.CartanTwistCriterion

/-! The conjugation of an algebraic Harish-Chandra pair for the compact real form. -/

noncomputable section


open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

open ClassicalFPP.SectionSeven

variable (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)

local notation "γ" => P.pairCoordinatesConjugation hr
local notation "θ" => complexificationLieEquiv P.theta
local notation "A" => ℂ ⊗[ℝ] A₀

/-- Conjugation for the compact real form acts on the Lie algebra by the
Cartan involution composed with the original conjugation. Both real forms
induce the same conjugation on the coordinate algebra of the compact group. -/
def compactConjugation : PairConjugation P.pairCoordinates where
  coordinate := (γ).coordinate
  lie := (γ).lie.trans (θ).toLinearEquiv
  involutive x := by
    change (θ) (complexificationConjugation g₀ ((θ) (complexificationConjugation g₀ x))) = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      simp only [complexificationConjugation_tmul, complexificationLieEquiv_tmul,
        Complex.conj_conj, P.isCartan.1 x]
  bracket x y := by
    change (θ) ((γ).lie ⁅x, y⁆) = ⁅(θ) ((γ).lie x), (θ) ((γ).lie y)⁆
    rw [(γ).bracket, LieEquiv.map_lie]
  adjoint p x := by
    change (θ) ((γ).lie (atPoint p.ofConv P.pairCoordinates.adjoint x)) =
      atPoint ((γ).coordinate.point p).ofConv P.pairCoordinates.adjoint ((θ) ((γ).lie x))
    rw [(γ).adjoint]
    exact (atPoint_natural ((γ).coordinate.point p).ofConv
      (c := P.pairCoordinates.adjoint) (d := P.pairCoordinates.adjoint)
      (θ).toLieHom.toLinearMap h ((γ).lie x)).symm
  inclusion D := by
    change (θ) ((γ).lie (P.pairCoordinates.inclusion D)) = _
    rw [(γ).inclusion]
    exact SectionSix.cartan_fixes_inclusion P _

local notation "κ" => compactConjugation hr h

/-- On a real infinitesimal generator, conjugation for the compact
real form acts by the Cartan involution. -/
theorem compactConjugation_lie_real (x : g₀) :
    (κ).lie ((1 : ℂ) ⊗ₜ[ℝ] x) = (1 : ℂ) ⊗ₜ[ℝ] P.theta x := by
  change (θ) (complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] x)) = _
  rw [complexificationConjugation_tmul, map_one, complexificationLieEquiv_tmul]

variable (X : HC.{0} R.pair)
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

/-- Restrict a nondegenerate Hermitian form for the compact conjugation
to the real compact group and the real infinitesimal generators. -/
theorem compactRealFormPairing_of_invariantForm (hs : Simple X)
    (H : (V).InvariantHermitianForm (κ)) (hne : H.toForm.Nondegenerate) :
    HasCompactRealFormPairing (P := P) X := by
  refine ⟨H.toForm, ?_, ?_, ?_⟩
  · let : Nontrivial (V).V := ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hs).1
    obtain ⟨v, hv⟩ := exists_ne (0 : (V).V)
    intro hz
    apply hv
    apply hne.1 v
    intro w
    rw [hz]
    rfl
  · intro k v w
    let p := toConv (complexPoint A₀ k)
    have hp : (κ).coordinate.point p = p := complexificationConjugation_fixed_realPoint k
    have he := H.compactInvariant p v w
    rw [hp] at he
    exact he
  · intro x v w
    have he := H.lieInvariant ((1 : ℂ) ⊗ₜ[ℝ] x) v w
    rw [compactConjugation_lie_real, map_neg] at he
    exact eq_neg_iff_add_eq_zero.mp he

end ClassicalFPP.ABPTV
