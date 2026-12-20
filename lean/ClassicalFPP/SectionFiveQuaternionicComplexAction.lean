import ClassicalFPP.SectionFiveQuaternionicComplex

/-! Complex linearity of the compact quaternionic spherical action. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "H" => Lp ℍ 2 (endSphereMeasure E)
local notation "K" => endQuaternionUnitaryGroup d × unitary ℍ

theorem endQuaternionProduct_complex_smul (A : endQuaternionUnitaryGroup d) (u : unitary ℍ)
    (z : ℂ) (f : H) :
    endQuaternionProductRepresentation (A, u) (z • f) =
      z • endQuaternionProductRepresentation (A, u) f := by
  apply Lp.ext
  have hp := ((endQuaternionSphereRight_preserving u).comp
    (endQuaternionLargeSphere_preserving A)).quasiMeasurePreserving.ae (Lp.coeFn_smul z f)
  filter_upwards [endQuaternionProductRepresentation_ae A u (z • f), hp,
    Lp.coeFn_smul z (endQuaternionProductRepresentation (A, u) f),
    endQuaternionProductRepresentation_ae A u f] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.smul_apply] at h2 h3
  rw [h1, h2, h3, h4]
  exact mul_smul_comm _ _ _

def endQuaternionComplexProductAction (g : K) : H →ₗ[ℂ] H where
  toFun := endQuaternionProductRepresentation g
  map_add' := map_add _
  map_smul' z f := endQuaternionProduct_complex_smul g.1 g.2 z f

theorem endQuaternionComplexProductAction_restrict (g : K) :
    (endQuaternionComplexProductAction g).restrictScalars ℝ =
      endQuaternionProductRepresentation g := rfl

def endQuaternionComplexProductRepresentation : Representation ℂ K H where
  toFun := endQuaternionComplexProductAction
  map_one' := by
    apply LinearMap.ext
    intro f
    change endQuaternionProductRepresentation 1 f = f
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    change endQuaternionProductRepresentation (g * h) f =
      endQuaternionProductRepresentation g (endQuaternionProductRepresentation h f)
    rw [map_mul]
    rfl

def endQuaternionComplexProductIsometry (g : K) : H →ₗᵢ[ℂ] H where
  toLinearMap := endQuaternionComplexProductAction g
  norm_map' f := endQuaternionProductRepresentation_norm g.1 g.2 f

theorem endQuaternionComplexProduct_inner (g : K) (f h : H) :
    ⟪endQuaternionComplexProductRepresentation g f,
      endQuaternionComplexProductRepresentation g h⟫_ℂ = ⟪f, h⟫_ℂ :=
  (endQuaternionComplexProductIsometry g).inner_map_map f h

def endQuaternionComplexFiberRepresentation : Representation ℂ K ℍ where
  toFun g := (Unitary.mulLeft ℂ ℍ g.2).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro w
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro w
    simp

end ClassicalFPP.SectionFive
