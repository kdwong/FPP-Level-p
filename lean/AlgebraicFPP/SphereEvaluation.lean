import SharedGK.Modules.Basic
import AlgebraicFPP.SphereRows
import AlgebraicFPP.SpherePolynomial

/-! The compact Casimir multiplier for the two normalized evaluations. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

variable {ι V W : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

local notation "dimK" => (Fintype.card ι : ℂ)

namespace PlaneActions

variable (P : PlaneActions ι V) (B : ι → ι → End ℂ W) {a : ℂ}

variable {P B} {e : V →ₗ[ℂ] W} {c t : ℂ} {D : Set ℂ}
    (h : P.CasimirRelations) (hb : FibreRelations B a) (he : P.Evaluates B t 1 e)
    (hw : Weights P.omega D)

local notation "R" => shift P.omega c
local notation "Δ" => discriminant (offset dimK a) t c

include h hb he in
private theorem longitudinal_quadratic {v : V} (hv : P.omega v = c • v) :
    (Δ) • e (P.H v) + (2 : ℂ) • e ((R) ((R) (P.H v))) -
      (2*(t+2)) • e ((R) (P.H v)) = ((Δ)*((t-dimK)/2)) • e v := by
  have h₀ : e (P.H v) = (Column.row dimK a c t 0).p • e v :=
    (evaluates_moments h hb he c 0).first v hv
  have h₁ : e ((R) (P.H v)) = (Column.row dimK a c t 1).p • e v :=
    (evaluates_moments h hb he c 1).first v hv
  have h₂ : e ((R) ((R) (P.H v))) = (Column.row dimK a c t 2).p • e v :=
    (evaluates_moments h hb he c 2).first v hv
  rw [h₂,h₁,h₀, smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul,
    (Column.quadratic_row dimK a c t).1]

include h hb he in
private theorem lateral_quadratic {v : V} (hv : P.omega v = c • v) (i : ι) :
    (Δ) • e (P.Y i v) + (2 : ℂ) • e ((R) ((R) (P.Y i v))) -
      (2*(t+2)) • e ((R) (P.Y i v)) = (-(Δ)) • e (P.A i v) := by
  let u := Column.row dimK a c t
  have h₀ : e (P.Y i v) = (u 0).q • e (P.A i v) + (u 0).r • P.mixed B e i v :=
    (evaluates_moments h hb he c 0).second v hv i
  have h₁ : e ((R) (P.Y i v)) = (u 1).q • e (P.A i v) + (u 1).r • P.mixed B e i v :=
    (evaluates_moments h hb he c 1).second v hv i
  have h₂ : e ((R) ((R) (P.Y i v))) = (u 2).q • e (P.A i v) + (u 2).r • P.mixed B e i v :=
    (evaluates_moments h hb he c 2).second v hv i
  have hq := (Column.quadratic_row dimK a c t).2
  rw [h₂,h₁,h₀,two_terms]
  unfold u
  rw [hq.1,hq.2,zero_smul,add_zero]

private theorem cancel_scalar (a : ℂ) (ha : a ≠ 0) {x y : W}
    (he : a • x = a • y) : x = y := by
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using
    congrArg (fun u : W ↦ a⁻¹ • u) he

include h hb he hw in
private theorem longitudinal_opposite_eigen
    (F : SpectrumFactors D (offset (Fintype.card ι : ℂ) a) t) {v : V} (hv : P.omega v = c • v) (hc : c ∈ D) :
    (e.comp (hw.multiplier F.value)) (P.H v) =
      ((t + (-1 : ℂ) * dimK) / 2) • (e.comp (hw.multiplier F.value)) v := by
  have h₁ := evaluated_multiplier (Ω := P.omega) hw F c hc e (P.H v)
    (longitudinal_invisible h hb he hv)
  have h₂ := congrArg (fun x : W ↦ (F.value c : ℂ) • x) (longitudinal_quadratic h hb he hv)
  have h₃ : (F.value c : ℂ) • (((Δ) * ((t - dimK) / 2)) • e v) =
      (Δ) • (((t + (-1 : ℂ) * dimK) / 2) • e (hw.multiplier F.value v)) := by
    rw [hw.multiplier_apply _ c hv, map_smul]
    simp only [smul_smul]
    congr 1
    ring
  exact cancel_scalar (Δ) (F.regular c hc) (h₁.trans (h₂.trans h₃))

include h hb he hw in
private theorem lateral_opposite_eigen
    (F : SpectrumFactors D (offset (Fintype.card ι : ℂ) a) t) {v : V} (hv : P.omega v = c • v) (hc : c ∈ D) (i : ι) :
    (e.comp (hw.multiplier F.value)) (P.Y i v) =
      (-1 : ℂ) • (e.comp (hw.multiplier F.value)) (P.A i v) := by
  have h₁ := evaluated_multiplier (Ω := P.omega) hw F c hc e (P.Y i v)
    (lateral_invisible h hb he hv i)
  have h₂ := congrArg (fun x : W ↦ (F.value c : ℂ) • x) (lateral_quadratic h hb he hv i)
  have h₃ : (F.value c : ℂ) • (-(Δ) • e (P.A i v)) =
      (Δ) • ((-1 : ℂ) • e (hw.multiplier F.value (P.A i v))) := by
    rw [hw.multiplier_apply _ c (P.compact_eigen h hv i), map_smul]
    simp only [smul_smul]
    congr 1
    ring
  exact cancel_scalar (Δ) (F.regular c hc) (h₁.trans (h₂.trans h₃))

include h hb he in
/-- The multiplier changes the sign of the nilradical equations and
the sign of the half sum, leaving the normalized character fixed. -/
theorem evaluate_opposite (F : SpectrumFactors D (offset (Fintype.card ι : ℂ) a) t) :
    P.Evaluates B t (-1) (e.comp (hw.multiplier F.value)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j v
    have hm := hw.multiplier_natural hw F.value (P.M i j)
      (fun x ↦ (h.transverse i j x).symm) v
    rw [LinearMap.comp_apply, ← hm, he.1, LinearMap.comp_apply]
  · intro v
    refine hw.induction
      (p := fun w ↦ (e.comp (hw.multiplier F.value)) (P.H w) = ((t + (-1 : ℂ) * dimK)/2) • (e.comp (hw.multiplier F.value)) w)
      ?_ (by simp) (fun x y hx hy ↦ by simp only [map_add,hx,hy,smul_add]) v
    exact fun c hc v hv ↦ longitudinal_opposite_eigen h hb he hw F hv hc
  · intro i v
    refine hw.induction
      (p := fun w ↦ (e.comp (hw.multiplier F.value)) (P.Y i w) = (-1 : ℂ) • (e.comp (hw.multiplier F.value)) (P.A i w))
      ?_ (by simp) (fun x y hx hy ↦ by simp only [map_add,hx,hy,smul_add]) v
    exact fun c hc v hv ↦ lateral_opposite_eigen h hb he hw F hv hc i

end PlaneActions
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
