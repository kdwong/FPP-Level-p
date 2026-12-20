import ClassicalFPP.ExtremalCoinvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering

/-! Grading eigenspaces and nilradical quotients obtained from a highest line. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.LieCochain

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [LieModule.IsIrreducible ℂ L V]
  (n₀ b₀ : LieSubalgebra ℂ L) (hspan : n₀.toSubmodule ⊔ b₀.toSubmodule = ⊤)
  (H : L) {J : Type*} (α : J → ℂ)
  (hn₀ : n₀.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
  (z : ℂ) (v : V) (hv : v ≠ 0) (hHv : ⁅H, v⁆ = z • v)
  (hbv : ∀ Y ∈ b₀, ∃ c : ℂ, ⁅Y, v⁆ = c • v)

include hspan hn₀ hv hHv hbv

/-- A generating highest line and homogeneous lowering directions give an
actual eigenspace decomposition, without any Hermitian form hypothesis. -/
theorem eigenspaces_eq_top_of_complementary_eigenvector :
    (⨆ t : ℂ, (LieModule.toEnd ℂ L V H).eigenspace t) = ⊤ := by
  let T := LieModule.toEnd ℂ L V H
  let S := ⨆ t : ℂ, T.eigenspace t
  let A : Submodule ℂ L :=
    { carrier := {Y | S ≤ S.comap (LieModule.toEnd ℂ L V Y)}
      zero_mem' := by intro w _; simpa only [Submodule.mem_comap, toEnd_apply_apply,
        zero_lie] using S.zero_mem
      add_mem' := by
        intro X Y hX hY w hw
        rw [Submodule.mem_comap, toEnd_apply_apply, add_lie]
        exact S.add_mem (hX hw) (hY hw)
      smul_mem' := by
        intro c Y hY w hw
        rw [Submodule.mem_comap, toEnd_apply_apply, smul_lie]
        exact S.smul_mem c (hY hw) }
  have hn : n₀.toSubmodule ≤ A := hn₀.trans (iSup_le fun j Y hY ↦ by
    change S ≤ S.comap (LieModule.toEnd ℂ L V Y)
    refine iSup_le fun t w hw ↦ ?_
    have hYH := Module.End.mem_eigenspace_iff.mp hY
    have hwH := Module.End.mem_eigenspace_iff.mp hw
    change ⁅H, Y⁆ = (-α j) • Y at hYH
    change ⁅H, w⁆ = t • w at hwH
    apply Submodule.mem_iSup_of_mem (t - α j)
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, ⁅Y, w⁆⁆ = (t - α j) • ⁅Y, w⁆
    rw [leibniz_lie, hYH, hwH, smul_lie, lie_smul]
    module)
  let S' : LieSubmodule ℂ n₀ V :=
    { S with lie_mem := fun {Y _} hw ↦ hn Y.property hw }
  have hle : (LieSubmodule.lieSpan ℂ n₀ ({v} : Set V)).toSubmodule ≤ S :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      (show v ∈ S' from Submodule.mem_iSup_of_mem z
        (Module.End.mem_eigenspace_iff.mpr hHv)))
  rw [lieSpan_eq_top_of_complementary_eigenvector n₀ b₀ hspan v hv hbv] at hle
  exact top_unique hle

/-- A cyclic highest line has maximal real grading eigenvalue when every
lowering direction has a nonnegative real grading weight. -/
theorem realPart_le_of_nonnegative_lowering_weights
    (hα : ∀ j, 0 ≤ (α j).re)
    (t : ℂ) (w : V) (hw : w ≠ 0) (hHw : ⁅H, w⁆ = t • w) :
    t.re ≤ z.re := by
  let T := LieModule.toEnd ℂ L V H
  let S := ⨆ u ∈ {u : ℂ | u.re ≤ z.re}, T.eigenspace u
  have hS (u : ℂ) (hu : u.re ≤ z.re) : T.eigenspace u ≤ S :=
    le_iSup_of_le u (le_iSup (fun _ : u.re ≤ z.re ↦ T.eigenspace u) hu)
  let A : Submodule ℂ L :=
    { carrier := {Y | S ≤ S.comap (LieModule.toEnd ℂ L V Y)}
      zero_mem' := by intro x _; simpa only [Submodule.mem_comap, toEnd_apply_apply,
        zero_lie] using S.zero_mem
      add_mem' := by
        intro X Y hX hY x hx
        rw [Submodule.mem_comap, toEnd_apply_apply, add_lie]
        exact S.add_mem (hX hx) (hY hx)
      smul_mem' := by
        intro c Y hY x hx
        rw [Submodule.mem_comap, toEnd_apply_apply, smul_lie]
        exact S.smul_mem c (hY hx) }
  have hn : n₀.toSubmodule ≤ A := hn₀.trans (iSup_le fun j Y hY ↦ by
    change S ≤ S.comap (LieModule.toEnd ℂ L V Y)
    refine iSup_le fun u ↦ iSup_le fun hu x hx ↦ ?_
    have hYH := Module.End.mem_eigenspace_iff.mp hY
    have hxH := Module.End.mem_eigenspace_iff.mp hx
    change ⁅H, Y⁆ = (-α j) • Y at hYH
    change ⁅H, x⁆ = u • x at hxH
    have hu' : u.re ≤ z.re := hu
    apply hS (u - α j) (by rw [Complex.sub_re]; linarith [hα j])
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, ⁅Y, x⁆⁆ = (u - α j) • ⁅Y, x⁆
    rw [leibniz_lie, hYH, hxH, smul_lie, lie_smul]
    module)
  let S' : LieSubmodule ℂ n₀ V :=
    { S with lie_mem := fun {Y _} hx ↦ hn Y.property hx }
  have hle : (LieSubmodule.lieSpan ℂ n₀ ({v} : Set V)).toSubmodule ≤ S :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      (show v ∈ S' from hS z le_rfl (Module.End.mem_eigenspace_iff.mpr hHv)))
  rw [lieSpan_eq_top_of_complementary_eigenvector n₀ b₀ hspan v hv hbv] at hle
  by_contra hnot
  have ht : z.re < t.re := lt_of_not_ge hnot
  have hd : Disjoint (T.eigenspace t) S :=
    T.eigenspaces_iSupIndep.disjoint_biSup
      (show t ∉ {u : ℂ | u.re ≤ z.re} from not_le.mpr ht)
  exact hw (Submodule.disjoint_def.mp hd w
    (Module.End.mem_eigenspace_iff.mpr hHw) (hle Submodule.mem_top))

/-- The original highest eigenvalue is maximal when all lowering weights
have nonnegative real part. -/
theorem maximalEigenspace_of_nonnegative_lowering_weights
    (hα : ∀ j, 0 ≤ (α j).re) :
    (LieModule.toEnd ℂ L V H).eigenspace z ≠ ⊥ ∧
      ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L V H).eigenspace t = ⊥ := by
  have hvE : v ∈ (LieModule.toEnd ℂ L V H).eigenspace z :=
    Module.End.mem_eigenspace_iff.mpr hHv
  refine ⟨fun he ↦ hv (by simpa only [he, Submodule.mem_bot] using hvE), ?_⟩
  intro t ht
  apply bot_unique
  intro w hw
  change w = 0
  by_contra hw0
  exact (not_le_of_gt ht) (realPart_le_of_nonnegative_lowering_weights
    n₀ b₀ hspan H α hn₀ z v hv hHv hbv hα t w hw0
      (Module.End.mem_eigenspace_iff.mp hw))

/-- The actual negative-nilradical quotient is irreducible under the
degree-zero Levi, using highest-line generation in place of a positive
Hermitian reference form. -/
theorem actionCoinvariants_irreducible_of_highestEigenline
    (hα : ∀ j, 0 ≤ (α j).re)
    (n b l : LieSubalgebra ℂ L) (hnb : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    {I K : Type*} (β : I → ℂ) (γ : K → ℂ)
    (hβ : ∀ i, 0 < (β i).re) (hγ : ∀ k, 0 < (γ k).re)
    (hn : n.toSubmodule ≤ ⨆ i, (LieModule.toEnd ℂ L L H).eigenspace (-β i))
    (hb : b.toSubmodule ≤ l.toSubmodule ⊔
      ⨆ k, (LieModule.toEnd ℂ L L H).eigenspace (γ k))
    (hl : ∀ X ∈ l, ⁅H, X⁆ = 0) :
    Nontrivial (ActionCoinvariants ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)) ∧
      ∀ U : Submodule ℂ (ActionCoinvariants
          ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)),
        (∀ X : L, X ∈ l → ∀ w : V,
          (actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp
            n.incl.toLinearMap)).mkQ w ∈ U →
          (actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp
            n.incl.toLinearMap)).mkQ ⁅X, w⁆ ∈ U) → U = ⊥ ∨ U = ⊤ := by
  obtain ⟨hne, hmax⟩ := maximalEigenspace_of_nonnegative_lowering_weights
    n₀ b₀ hspan H α hn₀ z v hv hHv hbv hα
  exact actionCoinvariants_irreducible_of_maximalEigenspace n b l hnb H β γ
    hβ hγ hn hb hl z
    (eigenspaces_eq_top_of_complementary_eigenvector n₀ b₀ hspan H α hn₀ z v hv hHv hbv)
    hmax hne

/-- The original highest vector survives the canonical quotient by every
strictly negative grading subalgebra. -/
theorem highestEigenline_quotient_ne_zero
    (hα : ∀ j, 0 ≤ (α j).re) (n : LieSubalgebra ℂ L)
    {I : Type*} (β : I → ℂ) (hβ : ∀ i, 0 < (β i).re)
    (hn : n.toSubmodule ≤ ⨆ i, (LieModule.toEnd ℂ L L H).eigenspace (-β i)) :
    (actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp
      n.incl.toLinearMap)).mkQ v ≠ 0 := by
  let T := LieModule.toEnd ℂ L V H
  obtain ⟨_, hmax⟩ := maximalEigenspace_of_nonnegative_lowering_weights
    n₀ b₀ hspan H α hn₀ z v hv hHv hbv hα
  have hR := negative_actionCoinvariantRelations_le_lower n H β hβ hn z
    (eigenspaces_eq_top_of_complementary_eigenvector n₀ b₀ hspan H α hn₀ z v hv hHv hbv) hmax
  have hd : Disjoint (T.eigenspace z)
      (⨆ t ∈ {t : ℂ | t.re < z.re}, T.eigenspace t) :=
    T.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  intro he
  have hmem : v ∈ (actionCoinvariantRelations
      ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)).mkQ.ker := he
  rw [Submodule.ker_mkQ] at hmem
  exact hv (Submodule.disjoint_def.mp (hd.mono_right hR) v
    (Module.End.mem_eigenspace_iff.mpr hHv) hmem)

end ClassicalFPP
