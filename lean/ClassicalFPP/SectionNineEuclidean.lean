import Mathlib.LinearAlgebra.BilinearForm.Basic
import ClassicalFPP.SectionNineSimple
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix

/-! The Euclidean form on the spaces of diagonal coefficients. -/
noncomputable section
namespace ClassicalFPP
open RankOneTransition

theorem RankOneTransition.selfAdjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) {R : Module.End ℝ V}
    (h : ∀ v w, b (R v) w = b v (R w)) (c u : ℝ) (v w : V) :
    b (operator R c u v) w = b v (operator R c u w) := by
  simp only [operator,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.id_apply,map_add,map_smul,map_sub,h]

namespace SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)

/-- The ordinary Euclidean bilinear form on coordinate tuples. -/
def euclidean (n : ℕ) : LinearMap.BilinForm ℝ (Fin (n+1) → ℝ) := dotProductBilin ℝ ℝ

theorem euclidean_apply (v w : I → ℝ) : euclidean n v w = ∑ i, v i * w i := rfl

theorem euclidean_continuous (n : ℕ) :
    Continuous fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦ euclidean n p.1 p.2 := by
  simp only [euclidean_apply]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i |>.comp continuous_fst).mul
    (continuous_apply i |>.comp continuous_snd)

theorem euclidean_pos (v : I → ℝ) (hv : v ≠ 0) : 0 < euclidean n v v := by
  have h : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem euclidean_symm (v w : I → ℝ) : euclidean n v w = euclidean n w v :=
  dotProduct_comm v w

theorem euclidean_swap (i : Fin n) (v w : I → ℝ) :
    euclidean n (v ∘ adjacent i) w = euclidean n v (w ∘ adjacent i) := by
  rw [euclidean_apply,euclidean_apply]
  have h := Equiv.sum_comp (adjacent i) (fun j ↦ v j * w (adjacent i j))
  simpa only [Function.comp_apply,adjacent_involutive i _] using h

/-- The trace form on the real traceless diagonal. -/
def traceForm (n : ℕ) : LinearMap.BilinForm ℝ (Diagonal n) := LinearMap.BilinForm.restrict (euclidean n) (Diagonal n)

theorem traceForm_continuous (n : ℕ) :
    Continuous fun p : Diagonal n × Diagonal n ↦ traceForm n p.1 p.2 :=
  (euclidean_continuous n).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

theorem traceForm_pos (v : Diagonal n) (hv : v ≠ 0) : 0 < traceForm n v v :=
  euclidean_pos v.val (fun h ↦ hv (Subtype.ext h))

theorem traceForm_reflection (i : Fin n) (v w : Diagonal n) :
    traceForm n (reflection i v) w = traceForm n v (reflection i w) :=
  euclidean_swap i v.val w.val

end SectionNine
end ClassicalFPP
