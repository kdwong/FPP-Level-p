import AlgebraicFPP.PieriPositiveForm

/-! The trace identity comparing the two compact types. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

namespace PositiveForm
variable (g : PositiveForm V) (h : PositiveForm W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (H : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ)

theorem trace_exchange {m n : ℕ} (e : Fin m → V) (d : Fin n → W)
    (he : ∀ v, ∑ i, g.form (e i) v • e i = v)
    (hd : ∀ w, ∑ j, h.form (d j) w • d j = w)
    (b : W →ₗ[ℂ] V) (S : V →ₗ[ℂ] X) (T : W →ₗ[ℂ] X) :
    (∑ i, H (S (e i)) (T (g.adjoint h b (e i)))) = ∑ j, H (S (b (d j))) (T (d j)) := by
  trans ∑ i, ∑ j, g.form (b (d j)) (e i) * H (S (e i)) (T (d j))
  · refine sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← hd (g.adjoint h b (e i))]
    simp only [map_sum,map_smul,smul_eq_mul,g.adjoint_eq h]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← he (b (d j))]
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,g.symm.eq]

/-- The normalized lowest form gives the trace on the domain.
A negative scalar forces a negative vector on the adjacent type. -/
theorem adjacent_negative [Nontrivial V] {ι : Type} [Fintype ι]
    (b : ι → W →ₗ[ℂ] V) (S : ι → V →ₗ[ℂ] X) (T : W →ₗ[ℂ] X)
    (hT : ∀ w, T w = ∑ k, S k (b k w)) (z : ℂ) (hz : z.re < 0)
    (hc : ∀ x, ∑ k, H (S k x) (T (g.adjoint h (b k) x)) = z * g.form x x) :
    ∃ y, (H (T y) (T y)).re < 0 := by
  obtain ⟨e,hn,he⟩ := g.expansion
  obtain ⟨d,_,hd⟩ := h.expansion
  have htrace : (∑ i, z * g.form (e i) (e i)) = ∑ j, H (T (d j)) (T (d j)) := by
    simp_rw [← hc]
    rw [sum_comm]
    simp_rw [g.trace_exchange h H e d he hd]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    have hb : H (T (d j)) (T (d j)) = H (∑ k, S k (b k (d j))) (T (d j)) :=
      congrArg (fun x ↦ H x (T (d j))) (hT _)
    rw [hb]
    simp only [map_sum,LinearMap.sum_apply]
  have hm : (∑ i, (z * g.form (e i) (e i)).re) < 0 := by
    haveI : Nonempty (Fin (Module.finrank ℂ V)) := Fin.pos_iff_nonempty.mp
      (Module.finrank_pos (R := ℂ) (M := V))
    refine sum_neg (fun i _ ↦ ?_) univ_nonempty
    rw [Complex.mul_re,Complex.conj_eq_iff_im.mp (g.symm.eq _ _),mul_zero,sub_zero]
    exact mul_neg_of_neg_of_pos hz (g.pos _ (hn i))
  rw [← Complex.re_sum,htrace,Complex.re_sum] at hm
  by_contra! he
  exact hm.not_ge (sum_nonneg fun i _ ↦ he (d i))

end PositiveForm

end UnitaryPieri

end ClassicalFPP
