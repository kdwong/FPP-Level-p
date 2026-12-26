import ClassicalFPP.LieEigenvalueCoset
import ClassicalFPP.SectionSixCompactRootCoordinates

/-! The parity of a signed sum of the compact weights in type D. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSeven

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g)

theorem ad_spectrum_lattice (H : C.h) (d : ℂ)
    (hr : ∀ γ : C.h.root, ∃ m : ℤ, γ.1 H = d * (m : ℂ)) :
    (⨆ m : ℤ, (LieAlgebra.ad ℂ g H.val).eigenspace (d * (m : ℂ))) = ⊤ := by
  have he := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ C.h g)
  simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at he
  apply top_unique
  rw [← he]
  refine iSup_le fun α X hX ↦ ?_
  have hm : ∃ m : ℤ, α H = d * (m : ℂ) := by
    by_cases h : α.IsNonZero
    · exact hr ⟨α,by simpa [LieSubalgebra.root] using h⟩
    have hz : (α : C.h → ℂ) = 0 := not_not.mp h
    exact ⟨0,by rw [hz]; simp⟩
  obtain ⟨m,hm⟩ := hm
  apply Submodule.mem_iSup_of_mem m
  apply Module.End.mem_eigenspace_iff.mpr
  exact (IsKilling.lie_eq_smul_of_mem_rootSpace hX H).trans
    (congrArg (fun c : ℂ ↦ c • X) hm)

theorem even_root_spectrum {I : Type} (e : I → Module.Dual ℂ C.h)
    (h : Set.range (fun γ : C.h.root ↦ γ.1.toLinear) = compactRowCoordinateRoots (Fin 0) e)
    (H : C.h) (hs : ∀ i, e i H = 1 ∨ e i H = -1) :
    (⨆ m : ℤ, (LieAlgebra.ad ℂ g H.val).eigenspace (2 * (m : ℂ))) = ⊤ := by
  apply ad_spectrum_lattice C H 2
  intro γ
  have mem : γ.1.toLinear ∈ compactRowCoordinateRoots (Fin 0) e := h ▸ ⟨γ, rfl⟩
  rcases mem.2 with ⟨⟨k⟩,-⟩ | ⟨i,j,-,ha⟩
  · exact Fin.elim0 k
  change ∃ m : ℤ, (γ.1.toLinear : Module.Dual ℂ C.h) H = 2 * (m : ℂ)
  rcases ha with he | he | he <;> rw [he] <;>
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,hi,hj] <;>
    first | (use 0; norm_num; done) | (use 1; norm_num; done) | (use -1; norm_num)

end ClassicalFPP.SectionSeven
