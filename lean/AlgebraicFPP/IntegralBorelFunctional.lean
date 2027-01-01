import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralBorelPlane

/-! A chamber adapted to the ordinary parabolic and to the positive strings
of the discrete series. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 3100
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

namespace DiscreteBorel

open OrdinaryInduction
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g) {p : LieSubalgebra ℂ g} (hh : C.h ≤ p)
    (S K : C.h)
    (hy : ∀ α : C.h.root, 0 < (α.val C.positiveElement).re → (α.val S).re = 0 →
      0 ≤ (α.val K).re)
local notation "j" => LieSubalgebra.inclusion hh

theorem cartan_on_plane (d : p →ₗ⁅ℂ⁆ planeLie) (hk : d ((j) K) = planeH) (Y : C.h) :
    d ((j) Y) = diagonal (d ((j) Y)) • planeH := by
  apply diagonal_of_commute
  rw [←hk,←LieHom.map_lie,←LieHom.map_lie,trivial_lie_zero C.h C.h,map_zero,map_zero]

include hy in
theorem root_on_plane (d : p →ₗ⁅ℂ⁆ planeLie) (hS : d ((j) S) = 0)
    (hk : d ((j) K) = planeH)
    (α : C.h.root) (hα : 0 < (α.val C.positiveElement).re) (Y : p)
    (hY : Y.val ∈ rootSpace C.h α.val) :
    ∃ c : ℂ, d Y = c • planeE := by
  by_cases ha : d Y = 0
  · exact ⟨0,by rw [ha,zero_smul]⟩
  have he (X : C.h) : ⁅d ((j) X), d Y⁆ = α.val X • d Y := by
    have hb : ⁅(j) X,Y⁆ = α.val X • Y :=
      Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hY X)
    rw [← LieHom.map_lie,hb,map_smul]
  have hs : α.val S = 0 := by
    have e := he S
    rw [hS,zero_lie] at e
    exact (smul_eq_zero.mp e.symm).resolve_right ha
  refine raising_of_nonnegative _ (α.val K) (hy α hα (by rw [hs,Complex.zero_re]))
    (hk ▸ he K) (diagonal (d ((j) C.positiveElement))) _ hα ?_
  exact (congrArg (fun Z ↦ ⁅Z,d Y⁆) (cartan_on_plane C hh K d hk C.positiveElement).symm).trans
    (he C.positiveElement)

variable {B l I : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B l} [P.Presentation] {X : Representations.{0} P}
  {k : I → ℕ} {plane : I → l →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B} {chi : GroupLike ℂ B}

open private positive_vanishing_of_root_spaces from ClassicalFPP.SectionFourOrdinaryPlaneCartanFunctional

include hy in
theorem functional (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (proj : p →ₗ⁅ℂ⁆ l)
    (T : DiscretePlaneTensorRealization X k plane compact chi)
    (hS : ∀ i, plane i (proj ((j) S)) = 0)
    (hK : ∀ i, plane i (proj ((j) K)) = planeH) :
    ∃ (η : Dual ℂ C.h) (φ : Dual ℂ X.V), φ ≠ 0 ∧
      (∀ x : C.h, ∀ v, φ (X.action (proj ((j) x)) v) = η x * φ v) ∧
      ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
        φ (X.action (proj (LieSubalgebra.inclusion hn x)) v) = 0 := by
  let d := fun i ↦ (plane i).comp proj
  let w := fun i ↦ diagonal.comp ((d i).comp (j)).toLinearMap
  refine ⟨∑ i, (k i : ℂ) • w i,T.extremal,T.extremal_ne_zero,?_,?_⟩
  · intro x v
    refine (T.extremal_cartan (proj ((j) x)) (fun i ↦ w i x) (fun i ↦ cartan_on_plane C hh K (d i) (hK i) x) v).trans ?_
    simp [LinearMap.sum_apply,mul_comm]
  intro x v
  let f : Dual ℂ p := T.extremal.comp ((X.action.comp proj).toLinearMap.flip v)
  refine positive_vanishing_of_root_spaces C.h C.positiveElement p hn f ?_ x
  intro α hα Y hY
  exact T.extremal_positive _ (fun i ↦ root_on_plane C hh S K hy
    (d i) (hS i) (hK i) α hα Y hY) v

#print axioms functional
end DiscreteBorel
end ClassicalFPP.OrdinaryGrading
