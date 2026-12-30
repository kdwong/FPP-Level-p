import SharedGK.Modules.Basic
import AlgebraicFPP.SphereActions

/-! Evaluation of the two transverse contractions. -/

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

theorem sum_squares {e : V →ₗ[ℂ] W} (he : P.Equivariant B e)
    (hb : FibreRelations B a) {v : V} {c : ℂ} (hv : P.omega v = c • v) :
    (∑ i, e (P.A i (P.A i v))) = (dimK*a/2-c) • e v := by
  have hh := congrArg e hv
  have heq (i j : ι) (w : V) : e (P.M i j w) = B i j (e w) := he i j w
  simp only [omega_apply, map_sub, map_neg, map_smul, map_sum, heq, hb.squares] at hh
  let S : W := ∑ i, e (P.A i (P.A i v))
  change -S - (1/2 : ℂ) • (-(dimK*a) • e v) = c • e v at hh
  change S = _
  calc
    S = -(1/2 : ℂ) • (-(dimK*a) • e v) - (-S - (1/2 : ℂ) • (-(dimK*a) • e v)) := by module
    _ = _ := by rw [hh]; module

theorem mixed_contraction (h : P.CasimirRelations)
    {e : V →ₗ[ℂ] W} (he : P.Equivariant B e) (hb : FibreRelations B a) (v : V) :
    (∑ i, P.mixed B e i (P.A i v)) = (dimK*a/2) • e v := by
  let C (i j : ι) := B i j (e (P.A j (P.A i v)))
  have hh (i j : ι) : C i j + C j i = -B i j (B i j (e v)) := by
    have h' : P.A j (P.A i v) - P.A i (P.A j v) = -P.M i j v := by
      rw [h.bracket,h.skew j i,LinearMap.neg_apply]
    unfold C
    rw [hb.skew j i, LinearMap.neg_apply, ← sub_eq_add_neg, ← map_sub, ← map_sub,
      h', map_neg, he, map_neg]
  change (∑ i, ∑ j, C i j) = _
  have heq : (2 : ℂ) • (∑ i, ∑ j, C i j) = -∑ i, ∑ j, B i j (B i j (e v)) := by
    calc
      _ = (∑ i, ∑ j, C i j) + ∑ i, ∑ j, C j i := by
        rw [two_smul]
        congr 1
        exact Finset.sum_comm
      _ = ∑ i, ∑ j, (C i j + C j i) := by simp_rw [Finset.sum_add_distrib]
      _ = _ := by simp_rw [hh, Finset.sum_neg_distrib]
  rw [hb.squares] at heq
  calc
    _ = (1/2 : ℂ) • ((2 : ℂ) • (∑ i, ∑ j, C i j)) := by module
    _ = _ := by rw [heq]; module

variable {e f : V →ₗ[ℂ] W} {c : ℂ}

/-- A row records the evaluations of all boosts at a single Casimir
eigenvalue and the equivariance of the evaluating map. -/
structure HasRow (e f : V →ₗ[ℂ] W) (c : ℂ) (u : Column) : Prop where
  equivariant : P.Equivariant B f
  first : ∀ v, P.omega v = c • v → f (P.H v) = u.p • e v
  second : ∀ v, P.omega v = c • v → ∀ i, f (P.Y i v) =
    u.q • e (P.A i v) + u.r • P.mixed B e i v

variable {P B} {u : Column}

theorem HasRow.sum_compact (hf : P.HasRow B e f c u)
    (h : P.CasimirRelations) (he : P.Equivariant B e) (hb : FibreRelations B a)
    {v : V} (hv : P.omega v = c • v) :
    (∑ i, f (P.Y i (P.A i v))) =
      (u.q*(dimK*a/2-c)+u.r*(dimK*a/2)) • e v := by
  have hi (i : ι) := hf.second _ (P.compact_eigen h hv i) i
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    P.sum_squares B he hb hv, P.mixed_contraction B h he hb]
  module

theorem HasRow.sum_transverse (hf : P.HasRow B e f c u) (hb : FibreRelations B a)
    {v : V} (hv : P.omega v = c • v) (i : ι) :
    (∑ j, f (P.M i j (P.Y j v))) =
      u.q • P.mixed B e i v +
      u.r • (((2-dimK)/2) • P.mixed B e i v + a • e (P.A i v)) := by
  simp_rw [hf.equivariant i, hf.second _ hv, map_add, map_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  unfold mixed
  rw [hb.contraction (fun k ↦ e (P.A k v)) i]

end PlaneActions
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
