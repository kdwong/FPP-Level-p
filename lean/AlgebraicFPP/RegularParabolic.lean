import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.ParabolicCompactDegree

/-! A regular grading has Cartan Levi and the full positive half-sum. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace ProperThetaStableParabolic


variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta


variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (Q : ProperThetaStableParabolic P B)

variable (hr : ∀ a : Q.C.h.root, (a.val Q.grading).re ≠ 0)
include hr in
theorem levi_eq_cartan_of_regular : Q.l = Q.C.h := by
  ext x
  change x ∈ Q.l.toSubmodule ↔ x ∈ Q.C.h.toSubmodule
  rw [Q.levi_space]
  simp [hr]

include hr in
theorem leviCenter_of_regular : Q.leviCenter = ⊤ := by
  apply (LieAlgebra.isLieAbelian_iff_center_eq_top ℂ Q.l).mp
  rw [Q.levi_eq_cartan_of_regular hr]
  infer_instance

include hr in
theorem positive_iff_of_regular (a : Q.C.h.root) :
    0 < (a.val Q.grading).re ↔ Q.C.rootBase.IsPos a := by
  constructor
  · intro ha
    let R := Q.C.rootSystem
    let _ := R.indexNeg
    by_contra hn
    have hneg : Q.C.rootBase.IsPos (-a) := by
      rw [Q.C.rootBase_isPos_iff] at hn ⊢
      change 0 < (R.root (-a) Q.C.positiveElement).re
      rw [show R.root (-a) = -R.root a from R.root_eq_neg_iff.mpr rfl,LinearMap.neg_apply,
        Complex.neg_re,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hn) (Q.C.regular a)
    have hh := Q.adapted _ hneg
    change 0 ≤ (R.root (-a) Q.grading).re at hh
    rw [show R.root (-a) = -R.root a from R.root_eq_neg_iff.mpr rfl,LinearMap.neg_apply,
      Complex.neg_re,neg_nonneg] at hh
    exact ha.not_ge hh
  · exact fun ha ↦ lt_of_le_of_ne (Q.adapted a ha) (hr a).symm

include hr in
theorem rhoU_of_regular : Q.rhoU =
    (1 / 2 : ℂ) • ∑ a ∈ Finset.univ.filter Q.C.rootBase.IsPos, Q.C.rootSystem.root a := by
  unfold rhoU
  rw [show Finset.univ.filter (fun a : Q.C.h.root ↦ 0 < (a.val Q.grading).re) =
      Finset.univ.filter Q.C.rootBase.IsPos from
    Finset.filter_congr (fun a _ ↦ Q.positive_iff_of_regular hr a)]

theorem noncompactRadical_subsingleton (hall : P.k = ⊤) :
    Subsingleton Q.noncompactRadicalSubspace := by
  have hp : P.p = ⊥ := by
    have he := P.isCompl_k_p.inf_eq_bot
    rw [hall] at he
    exact (top_inf_eq P.p).symm.trans he
  have hz (x : Q.noncompactRadicalSubspace) : x.val.val = 0 := by
    have hx : x.val.val ∈ P.p := x.property
    rwa [hp,Submodule.mem_bot] at hx
  exact ⟨fun x y ↦ Subtype.ext (Subtype.ext ((hz x).trans (hz y).symm))⟩

end ProperThetaStableParabolic
end ClassicalFPP
