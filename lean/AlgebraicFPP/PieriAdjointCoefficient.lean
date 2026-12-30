import AlgebraicFPP.PieriCoefficient

/-! The opposite adjoint coefficients define an intertwiner in the reverse direction. -/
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
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
local notation "EndV" => Module.End ℂ V
local notation "EndW" => Module.End ℂ W

variable {b g} {M M' : Module.End ℂ V} {N N' : Module.End ℂ W} {i j : I}

/-- The matrix entries have the Hilbert–Schmidt pairing. The induced
form on the second type thus has the same compact adjoint relation. -/
theorem Coefficient.pulled_adjoint (h : Coefficient b M N i j)
    (h' : Coefficient b M' N' j i) (hb : JointlyInjective b) (he : IsAdjoint g M M') :
    IsAdjoint (pulled b g hb) N N' := by
  intro x y
  change pullForm b g (N x) y = pullForm b g x (N' y)
  rw [pullForm_apply,pullForm_apply]
  have hl (u v : I) : g.form (b u v (N x)) (b u v y) =
      g.form (b u v x) (M' (b u v y)) +
        (if u = i then g.form (b j v x) (b u v y) else 0) -
        (if v = j then g.form (b u i x) (b u v y) else 0) := by
    rw [h]
    split_ifs <;> simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
      he _ _,map_zero,LinearMap.zero_apply]
  have hr (u v : I) : g.form (b u v x) (b u v (N' y)) =
      g.form (b u v x) (M' (b u v y)) +
        (if u = j then g.form (b u v x) (b i v y) else 0) -
        (if v = i then g.form (b u v x) (b u j y) else 0) := by
    rw [h']
    split_ifs <;> simp only [map_sub,map_add,map_zero]
  have hs (u i : I) (f : I → ℂ) :
      (∑ v, if u = i then f v else 0) = if u = i then ∑ v, f v else 0 := by
    by_cases h₀ : u = i <;> simp [h₀]
  simp only [hl,hr,sum_sub_distrib,sum_add_distrib,hs,sum_ite_eq',mem_univ,if_true]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def reverseAdjoint (b : I → I → W →ₗ[ℂ] V) (g : PositiveForm V)
    (h : PositiveForm W) (u v : I) : V →ₗ[ℂ] W :=
  g.adjoint h (b v u)

theorem Coefficient.reverse (h : Coefficient b M' N' j i) {q : PositiveForm W}
    (hg : IsAdjoint g M M') (hq : IsAdjoint q N N') :
    Coefficient (reverseAdjoint b g q) N M i j := by
  intro u v x
  apply q.separates
  intro y
  rw [map_sub,map_add,← hq.symm y]
  by_cases hu : u = i <;> by_cases hv : v = j <;>
    simp only [hu,hv,if_true,if_false,reverseAdjoint,map_zero,← g.adjoint_eq,h _ _ y,
      map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.zero_apply,hg.symm _ _] <;> abel

theorem Coefficient.reverse_pulled (h : Coefficient b M N i j)
    (h' : Coefficient b M' N' j i) (hb : JointlyInjective b) (he : IsAdjoint g M M') :
    Coefficient (reverseAdjoint b g (pulled b g hb)) N M i j :=
  h'.reverse he (h.pulled_adjoint h' hb he)

end UnitaryPieri

end ClassicalFPP
