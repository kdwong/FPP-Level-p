import AlgebraicFPP.HighestGradeFunctional
import ClassicalFPP.RationalConnectedIntertwiners
import SharedGK.Subquotients.Multiplicities

/-! Rational compact intertwiners from the highest grading line. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

namespace HighestGrade
open RationalComodule
variable {B V W Y : Type} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ B Y]
local notation "LieB" => AlgebraicGroupLieAlgebra ℂ B
local notation "T" => RationalComodule.lieAction (B := B) V
local notation "S" => RationalComodule.lieAction (B := B) W

/-- A prescribed vector with the same infinitesimal character on the
compact algebra as the maximal line is the image of its generator. -/
theorem lift_quotient [FiniteDimensional ℂ V]
    (hB : AlgebraicPointsSeparate B) (hred : IsLinearlyReductive.{0} B)
    (hconn : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (q : TauCeti.Comodule.Hom ℂ B Y W) (hq : Function.Surjective q)
    (H : LieB) (hc : ∀ D : LieB, ⁅H,D⁆ = 0)
    {z : ℂ} {v : V} (h : HighestGrade ((T) H) z v) (hv : v ≠ 0)
    (w : W) (hw : ∀ D : LieB, ∃ c : ℂ, (T) D v = c • v ∧ (S) D w = c • w) :
    ∃ F : TauCeti.Comodule.Hom ℂ B V Y, q (F v) = w := by
  obtain ⟨φ,hφ⟩ := h.exists_dual hv
  have he (D : LieB) (u : V) : (T) H ((T) D u) = (T) D ((T) H u) := by
    have e := LinearMap.congr_fun ((T).map_lie H D) u
    rw [hc D,map_zero,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
      Module.End.mul_apply,LinearMap.zero_apply] at e
    exact sub_eq_zero.mp e.symm
  let f := φ.smulRight w
  have hf (D : LieB) (x : V) : f ((T) D x) = (S) D (f x) := by
    obtain ⟨c,hc',hw'⟩ := hw D
    change φ ((T) D x) • w = (S) D (φ x • w)
    rw [hφ.eigen h ((T) D) (he D) c hc',map_smul,hw',mul_smul,smul_comm]
  let b : TauCeti.Comodule.Hom ℂ B V W :=
    ⟨f,colinear_of_lieIntertwining_of_connected hB hconn f hf⟩
  obtain ⟨F,hF⟩ := postcompose_surjective hred q hq b
  refine ⟨F,(DFunLike.congr_fun hF v).trans ?_⟩
  change φ v • w = w
  rw [hφ.1,one_smul]

end HighestGrade

end ClassicalFPP
