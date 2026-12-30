import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering

/-! Generation by a subspace stable under a complementary subalgebra. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.HighestVector

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]


/-- In an irreducible module, the span under the lowering algebra of
any nonzero subspace stable under a complementary Borel is the whole
module. The sum of the two subalgebras need not be direct. -/
theorem generate [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hs : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (S : Submodule ℂ V) (hne : S ≠ ⊥)
    (hb : ∀ Y ∈ b, ∀ v ∈ S, ⁅Y,v⁆ ∈ S) :
    (LieSubmodule.lieSpan ℂ n (S : Set V)).toSubmodule = ⊤ := by
  let W := LieSubmodule.lieSpan ℂ n (S : Set V)
  have hS : S ≤ W.toSubmodule := fun _ hx ↦ LieSubmodule.subset_lieSpan hx
  have split (X : L) : ∃ Y ∈ n, ∃ Z ∈ b, Y + Z = X := by
    have hX : X ∈ n.toSubmodule ⊔ b.toSubmodule := hs.symm ▸ Submodule.mem_top
    exact Submodule.mem_sup.mp hX
  have hW (v : V) (hv : v ∈ W) : ∀ X : L, ⁅X,v⁆ ∈ W := by
    induction hv using LieSubmodule.lieSpan_induction with
    | mem v hv =>
      intro X
      obtain ⟨Y,hY,Z,hZ,rfl⟩ := split X
      rw [add_lie]
      exact W.add_mem (W.lie_mem (x := (⟨Y,hY⟩ : n)) (hS hv)) (hS (hb Z hZ v hv))
    | zero => intro X; rw [lie_zero]; exact W.zero_mem
    | add v w _ _ iv iw =>
      intro X
      rw [lie_add]
      exact W.add_mem (iv X) (iw X)
    | smul t v _ iv =>
      intro X
      rw [lie_smul]
      exact W.smul_mem t (iv X)
    | lie Y v _ iv =>
      intro X
      change ⁅X,⁅(Y : L),v⁆⁆ ∈ W
      rw [leibniz_lie]
      exact W.add_mem (iv _) (W.lie_mem (x := Y) (iv X))
  let M : LieSubmodule ℂ L V :=
    { W.toSubmodule with
      lie_mem := fun {X v} hv ↦ hW v hv X }
  have ht : M = ⊤ := (eq_bot_or_eq_top M).resolve_left (by
    intro he
    have h : S ≤ M.toSubmodule := hS
    rw [he,LieSubmodule.bot_toSubmodule] at h
    exact hne (bot_unique h))
  exact (congrArg LieSubmodule.toSubmodule ht).trans LieSubmodule.top_toSubmodule

end ClassicalFPP.HighestVector
