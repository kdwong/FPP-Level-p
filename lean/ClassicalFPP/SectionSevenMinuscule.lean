import ClassicalFPP.SectionSevenHighest
import ClassicalFPP.SectionSevenPolytope
import ClassicalFPP.SectionSevenCoefficient

/-! The nonzero coefficient in the vector tensor product for type D. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem raised_halfRow (e : Basis (Fin r) ℂ M) (l : Fin r → ℕ) (j : Fin r) :
    halfRow e (highestRow l {j}) = e j + halfRow e (highestRow l ∅) := by
  apply e.repr.injective
  ext i
  by_cases h : j = i
  · subst j
    simp [highestRow]
    ring
  simp [highestRow, Ne.symm h]

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)

theorem root_grading :
    Grading (positiveRootSubalgebra h (-H)) (nonnegativeRootSubalgebra h H) H.val := by
  let n := ⨆ a : Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re), rootSpace h (a : h → ℂ)
  refine ⟨negative_sup_nonnegative_rootSubalgebra_eq_top h H, ?_, fun X hX ↦
    (show ⁅H,X⁆ ∈ n from n.lie_mem hX)⟩
  change (⨆ a : Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re),
    rootSpace h (a : h → ℂ)).toSubmodule ≤ _
  simp only [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
  apply Submodule.mem_iSup_of_mem (⟨-(a H), by simpa using ha⟩ : {z : ℂ // 0 < z.re})
  apply End.mem_eigenspace_iff.mpr
  change ⁅H.val,x⁆ = -(-a H) • x
  rw [neg_neg]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace hx H

def signedAxis (e : Basis (Fin r) ℂ (Dual ℂ h)) (i : Fin r ⊕ Fin r) : ℂ :=
  Sum.elim (fun j ↦ e j H) (fun j ↦ -e j H) i

namespace StandardD

variable {h H} {e : Basis (Fin r) ℂ (Dual ℂ h)} (D : StandardD h e H)
    {V W E : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [AddCommGroup E] [Module ℂ E] [LieRingModule g E]

include D
theorem signed_injective : Function.Injective (signedAxis h H e) := by
  rintro (i | i) (j | j) eq
  all_goals
    have he := congrArg Complex.re eq
    simp only [signedAxis, Sum.elim_inl, Sum.elim_inr, Complex.neg_re, neg_inj] at he
  · rw [D.ordered.injective he]
  · linarith [D.positive i, D.positive j]
  · linarith [D.positive i, D.positive j]
  rw [D.ordered.injective he]

theorem top {χ : Dual ℂ h} {u : V}
    (hu : IsHighestWeightVector h (positiveRootSubalgebra h H) χ u) :
    TopVector (nonnegativeRootSubalgebra h H) H.val (χ H) u := by
  refine ⟨hu.1, (LieModule.mem_weightSpace _ _).mp hu.2.1 H, ?_⟩
  intro Y hY
  have hb : Y ∈ (nonnegativeRootSubalgebra h H).toSubmodule := hY
  rw [nonnegative_rootSubalgebra_eq_cartan_sup_positive h H D.regular] at hb
  obtain ⟨A,hA,Z,hZ,hAZ⟩ := Submodule.mem_sup.mp hb
  refine ⟨χ ⟨A,hA⟩, ?_⟩
  rw [← hAZ, add_lie, hu.2.2 Z hZ, add_zero]
  exact (LieModule.mem_weightSpace _ _).mp hu.2.1 ⟨A,hA⟩

/-- Every equivariant projection to the minuscule constituent of
highest weight λ+eⱼ is nonzero on eⱼ⁺ ⊗ uλ. -/
theorem minuscule [LieModule.IsIrreducible ℂ g V] [LieModule.IsIrreducible ℂ g W]
    {l : Fin r → ℕ} {j : Fin r} {u : V} {w : W}
    (B : Basis (Fin r ⊕ Fin r) ℂ E)
    (hB : ∀ i, ⁅H.val, B i⁆ = signedAxis h H e i • B i)
    (hu : IsHighestWeightVector h (positiveRootSubalgebra h H)
      (halfRow e (highestRow l ∅)) u)
    (hw : IsHighestWeightVector h (positiveRootSubalgebra h H)
      (halfRow e (highestRow l {j})) w)
    (q : E ⊗[ℂ] V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (cov : ∀ X : g, ∀ (x : E) (y : V),
      q (⁅X,x⁆ ⊗ₜ[ℂ] y) + q (x ⊗ₜ[ℂ] ⁅X,y⁆) = ⁅X,q (x ⊗ₜ[ℂ] y)⁆) :
    q (B (.inl j) ⊗ₜ[ℂ] u) ≠ 0 := by
  have htop := D.top hw
  rw [raised_halfRow, LinearMap.add_apply] at htop
  exact (root_grading h H).projection B _ D.signed_injective hB (.inl j)
    (D.top hu) htop q hq cov

end StandardD
end ClassicalFPP.SectionSeven
