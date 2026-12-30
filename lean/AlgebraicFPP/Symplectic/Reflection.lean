import AlgebraicFPP.Symplectic.RegularCartan
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Tactic.Module

/-! Representatives of root reflections fixing the enveloping center. -/

noncomputable section
open LieAlgebra LieModule
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

namespace ClassicalFPP.InnerConjugacy
attribute [local instance] rational

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

theorem flow_three {X : g} (hn : IsNilpotent (ad ℂ g X)) (z : g)
    (hz : ⁅X,⁅X,⁅X,z⁆⁆⁆ = 0) :
    flow hn 1 z = z + ⁅X,z⁆ + (2 : ℂ)⁻¹ • ⁅X,⁅X,z⁆⁆ := by
  rw [flow_apply,one_smul]
  have h : (ad ℂ g X ^ 3) • z = 0 := by
    change (ad ℂ g X ^ 3) z = 0
    rw [pow_succ', pow_succ', pow_one]
    exact hz
  change IsNilpotent.exp (ad ℂ g X) • z = _
  rw [IsNilpotent.exp_smul_eq_sum h hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_one]
  change z + ⁅X,z⁆ + algebraMap ℚ ℂ (Nat.factorial 2 : ℚ)⁻¹ • ⁅X,⁅X,z⁆⁆ = _
  norm_num [Nat.factorial]

theorem flow_two {X : g} (hn : IsNilpotent (ad ℂ g X)) (z : g)
    (hz : ⁅X,⁅X,z⁆⁆ = 0) : flow hn 1 z = z + ⁅X,z⁆ := by
  rw [flow_three hn z (by rw [hz,lie_zero]),hz,smul_zero,add_zero]

/-- The product exp(ad e) exp(ad (-f)) exp(ad e) acts on the Cartan
by the reflection associated to the triple. -/
theorem triple_reflection {h e f : g} (ht : IsSl2Triple h e f)
    (he : IsNilpotent (ad ℂ g e)) (hf : IsNilpotent (ad ℂ g (-f)))
    (z : g) (u : ℂ) (hze : ⁅z,e⁆ = u • e) (hzf : ⁅z,f⁆ = (-u) • f) :
    flow he 1 (flow hf 1 (flow he 1 z)) = z - u • h := by
  have ee : ⁅e,z⁆ = -(u • e) := by rw [← lie_skew, hze]
  have ff : ⁅-f,z⁆ = -(u • f) := by rw [neg_lie, ← lie_skew f, hzf, neg_neg, neg_smul]
  have fe : ⁅-f,e⁆ = h := by rw [neg_lie, ← lie_skew f, neg_neg, ht.lie_e_f]
  have fh : ⁅-f,h⁆ = -((2 : ℂ) • f) := by
    rw [neg_lie, ← lie_skew f, neg_neg, ht.lie_h_f_nsmul, two_smul ℂ, two_smul ℕ]
  have eh : ⁅e,h⁆ = -((2 : ℂ) • e) := by
    rw [← lie_skew e, ht.lie_h_e_nsmul, two_smul ℂ, two_smul ℕ]
  have e0 : ⁅e,e⁆ = 0 := lie_self e
  have f0 : ⁅-f,f⁆ = 0 := by rw [neg_lie, lie_self, neg_zero]
  have e1 := flow_two he z (by rw [ee,lie_neg,lie_smul,e0,smul_zero,neg_zero])
  have e2 := flow_two he h (by rw [eh,lie_neg,lie_smul,e0,smul_zero,neg_zero])
  have e3 := flow_two he e (by rw [e0,lie_zero])
  have f1 := flow_two hf z (by rw [ff,lie_neg,lie_smul,f0,smul_zero,neg_zero])
  have f2 := flow_three hf e (by rw [fe,fh,lie_neg,lie_smul,f0,smul_zero,neg_zero])
  rw [e1,ee,map_add,map_neg,map_smul,f1,ff,f2,fe,fh]
  simp only [map_add, map_neg, map_smul, e1, e2, e3, ee, eh, e0]
  module


variable [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- Every root reflection has a representative acting trivially on the
center of the enveloping algebra. -/
theorem reflection (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (α : H.root) :
    ∃ s : g ≃ₗ⁅ℂ⁆ g, H.map s.toLieHom = H ∧ FixesCenter s ∧
      ∀ z : H, s z.val = (z - α.val z • IsKilling.coroot α.val : H).val := by
  have ha : α.val.IsNonZero := by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using α.property
  obtain ⟨h,e,f,ht,he,hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero ha
  have hh := IsSl2Triple.h_eq_coroot ha ht he hf
  have ha0 := mt (Weight.coe_eq_zero_iff α.val).mp ha
  have he' := isNilpotent_ad_of_mem_rootSpace H ha0 he
  have hf' := isNilpotent_ad_of_mem_rootSpace H (neg_ne_zero.mpr ha0)
    ((rootSpace H (-α.val)).neg_mem hf)
  let s := ((flow he' 1).trans (flow hf' 1)).trans (flow he' 1)
  let r (z : H) := z - α.val z • IsKilling.coroot α.val
  have hs (z : H) : s z.val = (r z).val := by
    have hz := triple_reflection ht he' hf' z.val (α.val z)
      (IsKilling.lie_eq_smul_of_mem_rootSpace he z)
      (IsKilling.lie_eq_smul_of_mem_rootSpace hf z)
    rw [hh] at hz
    exact hz
  refine ⟨s, ?_, ((flow_center he' 1).trans (flow_center hf' 1)).trans (flow_center he' 1), hs⟩
  ext z
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (hs ⟨a,ha⟩).symm ▸ (r ⟨a,ha⟩).property
  · intro hz
    let a : H := ⟨z,hz⟩
    refine ⟨(r a).val, (r a).property, (hs _).trans ?_⟩
    have hr : r (r a) = a := by
      have heval : α.val (r a) = - α.val a := by
        change (α.val.toLinear : Module.Dual ℂ H) (a - α.val a • IsKilling.coroot α.val) = _
        rw [map_sub,map_smul,Weight.toLinear_apply,Weight.toLinear_apply,
          IsKilling.root_apply_coroot ha,smul_eq_mul]
        ring
      change r a - α.val (r a) • IsKilling.coroot α.val = a
      rw [heval,neg_smul,sub_neg_eq_add]
      exact sub_add_cancel _ _
    exact congrArg Subtype.val hr

end ClassicalFPP.InnerConjugacy
