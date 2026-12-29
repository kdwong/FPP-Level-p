import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VermaPBWWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NegativeRootPBWBasis

/-! The highest-weight line of an actual Verma quotient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem eigenspace_le_span_of_eigenvectors
    {V J : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (c : ℂ) (v : V) (hv : T v = c • v)
    (w : J → V) (a : J → ℂ) (hspan : Submodule.span ℂ (Set.range w) = ⊤)
    (hw : ∀ j, T (w j) = a j • w j)
    (hc : ∀ j, a j = c → w j ∈ Submodule.span ℂ {v}) :
    T.eigenspace c ≤ Submodule.span ℂ {v} := by
  let S := Submodule.span ℂ {v}
  let B := ⨆ d : ℂ, ⨆ (_ : d ≠ c), T.eigenspace d
  have hS : S ≤ T.eigenspace c := Submodule.span_le.mpr (by
    rintro x (rfl : x = v)
    exact (Module.End.mem_eigenspace_iff).mpr hv)
  have htop : S ⊔ B = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : a j = c
    · exact Submodule.mem_sup_left (hc j hj)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (a j)
        (Submodule.mem_iSup_of_mem hj ((Module.End.mem_eigenspace_iff).mpr (hw j))))
  intro x hx
  obtain ⟨u, hu, z, hz, he⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := x))
  have hze : z ∈ T.eigenspace c := by
    have hsub := (T.eigenspace c).sub_mem hx (hS hu)
    simpa [← he] using hsub
  have hz0 : z = 0 := (Submodule.disjoint_def.mp (T.eigenspaces_iSupIndep c)) z hze hz
  rw [hz0, add_zero] at he
  exact he ▸ hu

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option maxHeartbeats 800000 in
theorem verma_quotient_highest_line
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (N : Submodule U (compactLieInducedModule b d)) :
    let V := compactLieInducedModule b d ⧸ N
    let v := N.mkQ (compactLieInducedGenerator b d 1)
    ∀ x : V, ι (H : g) • x = χ H • x → ∃ c : ℂ, x = c • v := by
  classical
  intro V v
  let T : Module.End ℂ V :=
    { toFun := fun x ↦ ι (H : g) • x
      map_add' := smul_add _
      map_smul' := fun c x ↦ smul_comm _ c x }
  obtain ⟨r, bp, α, hneg, hα⟩ := exists_negativeRootSubalgebra_weight_basis h H
  let bb := Module.finBasis ℂ b
  let word (xs : List (Fin r)) : V := pbwMonomial ℂ g (fun i ↦ (bp i : g)) xs • v
  let a (xs : List (Fin r)) : ℂ := χ H + (xs.map fun i ↦ α i H).sum
  obtain ⟨hspan, hword⟩ := span_lieInduced_quotient_root_words h b hb d χ hd _ hc bp bb α hα N
  have hv : T v = χ H • v := by simpa [word, T, v] using hword [] H
  have htop (xs : List (Fin r)) (ha : a xs = χ H) : word xs ∈ Submodule.span ℂ {v} := by
    cases xs with
    | nil => simp [word]
    | cons i xs =>
      have hn : ∀ ys : List (Fin r), ((ys.map fun j ↦ α j H).sum).re ≤ 0 := by
        intro ys
        induction ys with
        | nil => simp
        | cons j ys ih => simpa using add_nonpos (hneg j).le ih
      have hstrict : (a (i :: xs)).re < (χ H).re := by
        dsimp [a]
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        linarith [hneg i, hn xs]
      exact False.elim ((ne_of_lt hstrict) (congrArg Complex.re ha))
  intro x hx
  have hxS := eigenspace_le_span_of_eigenvectors T (χ H) v hv word a hspan
    (fun xs ↦ hword xs H) htop ((Module.End.mem_eigenspace_iff).mpr hx)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxS
  exact ⟨c, hc.symm⟩

end ClassicalFPP.SectionFive
