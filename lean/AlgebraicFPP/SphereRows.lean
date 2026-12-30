import AlgebraicFPP.SphereContraction

/-! Successive moments of normalized evaluation under the compact Casimir. -/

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

variable {P B} {e f : V →ₗ[ℂ] W} {c t : ℂ} {u : Column}

theorem HasRow.step (hf : P.HasRow B e f c u)
    (h : P.CasimirRelations) (he : P.Equivariant B e) (hb : FibreRelations B a) :
    P.HasRow B e (f.comp (shift P.omega c)) c (Column.step dimK a c u) := by
  refine ⟨P.shift_equivariant B h c hf.equivariant, ?_, ?_⟩
  · intro v hv
    have hex : shift P.omega c (P.H v) =
        dimK • P.H v - (2 : ℂ) • ∑ i, P.Y i (P.A i v) := by
      have hh := h.longitudinal v
      rw [hv,map_smul] at hh
      exact hh
    rw [LinearMap.comp_apply, hex, map_sub, map_smul, map_smul, map_sum,
      hf.first _ hv, hf.sum_compact h he hb hv]
    dsimp only [Column.step]
    module
  · intro v hv i
    have hex : shift P.omega c (P.Y i v) =
        (2-dimK) • P.Y i v + (2 : ℂ) • P.H (P.A i v) -
        (2 : ℂ) • ∑ j, P.M i j (P.Y j v) := by
      have hh := h.lateral i v
      rw [hv,map_smul] at hh
      exact hh
    rw [LinearMap.comp_apply, hex, map_sub, map_add, map_smul, map_smul, map_smul,
      map_sum, hf.second _ hv, hf.first _ (P.compact_eigen h hv i), hf.sum_transverse hb hv i]
    dsimp only [Column.step]
    module

theorem evaluates_moments (h : P.CasimirRelations) (hb : FibreRelations B a)
    (he : P.Evaluates B t 1 e) (c : ℂ) (n : ℕ) :
    P.HasRow B e (e.comp ((shift P.omega c)^n)) c (Column.row dimK a c t n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨he.1, ?_, ?_⟩
    · intro v _
      simpa only [LinearMap.comp_apply, Module.End.one_apply, Column.row,
        Column.start, one_mul] using he.2.1 v
    · intro v _ i
      simpa only [LinearMap.comp_apply, Module.End.one_apply, Column.row, Column.start,
        zero_smul, add_zero] using he.2.2 i v
  | succ n ih =>
    rw [pow_succ,Column.row]
    exact ih.step h he.1 hb

private theorem cubic_moment (R : End ℂ V) (q : ℂ) (x : V) (e : V →ₗ[ℂ] W) (n : ℕ) :
    e ((R^n) (cubicOperator R q x)) =
      e ((R^(n+3)) x) - (2 : ℂ) • e ((R^(n+2)) x) + (1-q) • e ((R^(n+1)) x) := by
  rw [cubicOperator_apply, map_add, map_sub, map_smul, map_smul,
    map_add, map_sub, map_smul, map_smul]
  simp only [pow_succ, Module.End.mul_apply]

theorem longitudinal_invisible (h : P.CasimirRelations) (hb : FibreRelations B a)
    (he : P.Evaluates B t 1 e) {v : V} (hv : P.omega v = c • v) :
    cubicOperator (shift P.omega c) (4*c+offset dimK a) (P.H v) ∈
      invisible (shift P.omega c) e := by
  apply (mem_invisible _ _ _).mpr
  intro n
  have hm (m : ℕ) : e (((shift P.omega c)^m) (P.H v)) = (Column.row dimK a c t m).p • e v :=
    (evaluates_moments h hb he c m).first v hv
  rw [cubic_moment, hm, hm, hm, smul_smul, smul_smul, ← sub_smul, ← add_smul,
    (Column.cubic_row dimK a c t n).1, zero_smul]

theorem lateral_invisible (h : P.CasimirRelations) (hb : FibreRelations B a)
    (he : P.Evaluates B t 1 e) {v : V} (hv : P.omega v = c • v) (i : ι) :
    cubicOperator (shift P.omega c) (4*c+offset dimK a) (P.Y i v) ∈
      invisible (shift P.omega c) e := by
  apply (mem_invisible _ _ _).mpr
  intro n
  have hm (m : ℕ) : e (((shift P.omega c)^m) (P.Y i v)) =
      (Column.row dimK a c t m).q • e (P.A i v) +
      (Column.row dimK a c t m).r • P.mixed B e i v :=
    (evaluates_moments h hb he c m).second v hv i
  rw [cubic_moment, hm, hm, hm]
  have hq := (Column.cubic_row dimK a c t n).2
  exact two_terms_cubic _ _ _ _ _ _ _ _ _ hq.1 hq.2

end PlaneActions
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
