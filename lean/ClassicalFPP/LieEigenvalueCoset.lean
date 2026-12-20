import ClassicalFPP.HighestGradingCoinvariants

/-! An adjoint eigenvalue lattice determines a single coset on an irreducible module. -/

noncomputable section
open LieAlgebra LieModule
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace ClassicalFPP
attribute [local instance] LieRing.ofAssociativeRing

/-- An irreducible module is spanned by the H-eigenspaces belonging to
the coset of any nonzero eigenvector, when the adjoint spectrum lies in dZ. -/
theorem eigenspaces_coset_eq_top_of_irreducible
    {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [LieModule.IsIrreducible ℂ L V]
    (H : L) (d z : ℂ)
    (hspan : (⨆ m : ℤ, (LieAlgebra.ad ℂ L H).eigenspace (d * (m : ℂ))) = ⊤)
    (v : V) (hv : v ≠ 0) (hz : ⁅H, v⁆ = z • v) :
    (⨆ a ∈ {a : ℂ | ∃ m : ℤ, a = z + d * (m : ℂ)},
      (LieModule.toEnd ℂ L V H).eigenspace a) = ⊤ := by
  let T := LieModule.toEnd ℂ L V H
  let E : Set ℂ := {a | ∃ m : ℤ, a = z + d * (m : ℂ)}
  let S := ⨆ a ∈ E, T.eigenspace a
  have hS (a : ℂ) (ha : a ∈ E) : T.eigenspace a ≤ S :=
    le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  let A : Submodule ℂ L :=
    { carrier := {Y | S ≤ S.comap (LieModule.toEnd ℂ L V Y)}
      zero_mem' := by
        intro x _
        simpa only [Submodule.mem_comap, toEnd_apply_apply, zero_lie] using S.zero_mem
      add_mem' := by
        intro Y Z hY hZ x hx
        rw [Submodule.mem_comap, toEnd_apply_apply, add_lie]
        exact S.add_mem (hY hx) (hZ hx)
      smul_mem' := by
        intro a Y hY x hx
        rw [Submodule.mem_comap, toEnd_apply_apply, smul_lie]
        exact S.smul_mem a (hY hx) }
  have hle : (⨆ m : ℤ, (LieAlgebra.ad ℂ L H).eigenspace (d * (m : ℂ))) ≤ A := by
    refine iSup_le fun m Y hY ↦ ?_
    change S ≤ S.comap (LieModule.toEnd ℂ L V Y)
    refine iSup₂_le fun a ha x hx ↦ ?_
    obtain ⟨n, hn⟩ := ha
    have hY' : ⁅H, Y⁆ = (d * (m : ℂ)) • Y := Module.End.mem_eigenspace_iff.mp hY
    have hx' : ⁅H, x⁆ = a • x := Module.End.mem_eigenspace_iff.mp hx
    apply hS (a + d * (m : ℂ))
      ⟨n + m, by rw [hn, Int.cast_add]; ring⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, ⁅Y, x⁆⁆ = (a + d * (m : ℂ)) • ⁅Y, x⁆
    rw [leibniz_lie, hY', hx', smul_lie, lie_smul]
    module
  have hAtop : A = ⊤ := top_unique (hspan ▸ hle)
  let U : LieSubmodule ℂ L V :=
    { S with lie_mem := fun {Y _} hx ↦
        (show Y ∈ A from hAtop ▸ Submodule.mem_top) hx }
  have hvU : v ∈ U := hS z ⟨0, by simp⟩ (Module.End.mem_eigenspace_iff.mpr hz)
  have hUtop : U = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top U).resolve_left fun hbot ↦
    hv (by simpa only [hbot, LieSubmodule.mem_bot] using hvU)
  exact congrArg LieSubmodule.toSubmodule hUtop

/-- If the adjoint eigenvalues of H lie in d times the integers, all
eigenvalues of H on an irreducible module lie in the same additive coset. -/
theorem eigenvalue_mem_coset_of_irreducible
    {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [LieModule.IsIrreducible ℂ L V]
    (H : L) (d z c : ℂ)
    (hspan : (⨆ m : ℤ, (LieAlgebra.ad ℂ L H).eigenspace (d * (m : ℂ))) = ⊤)
    (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (hz : ⁅H, v⁆ = z • v) (hc : ⁅H, w⁆ = c • w) :
    ∃ m : ℤ, c = z + d * (m : ℂ) := by
  let T := LieModule.toEnd ℂ L V H
  let E : Set ℂ := {a | ∃ m : ℤ, a = z + d * (m : ℂ)}
  let S := ⨆ a ∈ E, T.eigenspace a
  have hStop : S = ⊤ := eigenspaces_coset_eq_top_of_irreducible H d z hspan v hv hz
  by_contra hnot
  have hd : Disjoint (T.eigenspace c) S :=
    T.eigenspaces_iSupIndep.disjoint_biSup (show c ∉ E from hnot)
  exact hw (Submodule.disjoint_def.mp hd w
    (Module.End.mem_eigenspace_iff.mpr hc) (hStop ▸ Submodule.mem_top))

end ClassicalFPP
