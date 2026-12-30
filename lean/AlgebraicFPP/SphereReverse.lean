import AlgebraicFPP.SphereEvaluation

/-! Reversibility on the whole space of evaluations. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

variable {ι V W : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

local notation "dimK" => (Fintype.card ι : ℂ)

namespace PlaneActions

variable (P : PlaneActions ι V) (B : ι → ι → End ℂ W) {a : ℂ}

def reverse : PlaneActions ι V where
  H := -P.H
  Y i := -P.Y i
  A := P.A
  M := P.M

theorem reverse_omega : P.reverse.omega = P.omega := rfl

variable {P B} {t : ℂ} {e : V →ₗ[ℂ] W} {D : Set ℂ}

theorem CasimirRelations.reverse (h : P.CasimirRelations) : P.reverse.CasimirRelations := by
  refine ⟨h.skew,h.bracket,h.compact,h.transverse,?_,?_⟩
  · intro x
    rw [reverse_omega]
    simp only [PlaneActions.reverse, LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib]
    have he := h.longitudinal x
    calc
      _ = -(P.omega (P.H x) - P.H (P.omega x)) := by abel
      _ = _ := by rw [he]; module
  · intro i x
    rw [reverse_omega]
    simp only [PlaneActions.reverse, LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib]
    have he := h.lateral i x
    calc
      _ = -(P.omega (P.Y i x) - P.Y i (P.omega x)) := by abel
      _ = _ := by rw [he]; module

theorem evaluates_reverse (r : ℂ) :
    P.reverse.Evaluates B (-t) (-r) e ↔ P.Evaluates B t r e := by
  unfold Evaluates
  have hq : (-t + -r*dimK)/2 = -((t+r*dimK)/2) := by ring
  simp only [PlaneActions.reverse,Equivariant, LinearMap.neg_apply, map_neg, hq, neg_smul,
    neg_inj]

theorem evaluate_original (h : P.CasimirRelations) (hb : FibreRelations B a)
    (he : P.Evaluates B t (-1) e)
    (hw : Weights P.omega D) (F : SpectrumFactors D (offset dimK a) t) :
    P.Evaluates B t 1 (e.comp (hw.multiplier F.symm.value)) := by
  have hr := (evaluates_reverse _).mpr he
  rw [neg_neg] at hr
  exact (evaluates_reverse _).mp (evaluate_opposite h.reverse hb hr hw F.symm)

theorem evaluation_iff (h : P.CasimirRelations) (hb : FibreRelations B a)
    (hw : Weights P.omega D) (F : SpectrumFactors D (offset dimK a) t)
    (f : V →ₗ[ℂ] W) :
    P.Evaluates B t 1 f ↔ P.Evaluates B t (-1) (f.comp (hw.multiplier F.value)) := by
  refine ⟨fun he ↦ evaluate_opposite h hb he hw F, ?_⟩
  intro he
  have hu := evaluate_original h hb he hw F
  have hf : (f.comp (hw.multiplier F.value)).comp (hw.multiplier F.symm.value) = f :=
    LinearMap.ext fun v ↦ congrArg f (hw.inv_multiplier F.value v)
  rw [hf] at hu
  exact hu

end PlaneActions
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
