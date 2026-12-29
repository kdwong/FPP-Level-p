import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveVermaHighestLine
import Mathlib.Algebra.Algebra.Tower

/-! Scalar central action on an actual Verma quotient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option maxHeartbeats 800000 in
theorem verma_quotient_center_scalar
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (N : Submodule U (compactLieInducedModule b d)) :
    let V := compactLieInducedModule b d ⧸ N
    ∀ z : Subalgebra.center ℂ U, ∃ c : ℂ, ∀ x : V, (z : U) • x = c • x := by
  classical
  intro V z
  let v : V := N.mkQ (compactLieInducedGenerator b d 1)
  obtain ⟨r, bp, α, _, hα⟩ := exists_negativeRootSubalgebra_weight_basis h H
  let bb := Module.finBasis ℂ b
  let word (xs : List (Fin r)) : V := pbwMonomial ℂ g (fun i ↦ (bp i : g)) xs • v
  obtain ⟨hspan, hword⟩ := span_lieInduced_quotient_root_words h b hb d χ hd _ hc bp bb α hα N
  change Submodule.span ℂ (Set.range word) = ⊤ at hspan
  have hv : ι (H : g) • v = χ H • v := by simpa [v] using hword [] H
  have hcomm (a : U) : a * z.val = z.val * a := Subalgebra.mem_center_iff.mp z.property a
  have hzw : ι (H : g) • (z.val • v) = χ H • (z.val • v) := by
    rw [← mul_smul, hcomm, mul_smul, hv, smul_comm]
  obtain ⟨c, hcv⟩ := verma_quotient_highest_line h b hb H hc d χ hd N (z.val • v) hzw
  change z.val • v = c • v at hcv
  refine ⟨c, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span ℂ (Set.range word) := by rw [hspan]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨xs, rfl⟩ := hy
      change z.val • (pbwMonomial ℂ g (fun i ↦ (bp i : g)) xs • v) = _
      rw [← mul_smul, ← hcomm, mul_smul, hcv, smul_comm]
  | zero => simp
  | add x y _ _ hx hy => simp only [smul_add, hx, hy]
  | smul a x _ hx => rw [smul_comm z.val a, hx, smul_comm c a]

private theorem character_of_scalar_action
    {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    [Module A V] [IsScalarTower ℂ A V] [SMulCommClass A ℂ V]
    (hs : ∀ z : Subalgebra.center ℂ A, ∃ c : ℂ, ∀ x : V, (z : A) • x = c • x) :
    ∃ ψ : Subalgebra.center ℂ A →ₐ[ℂ] ℂ,
      ∀ (z : Subalgebra.center ℂ A) (x : V), (z : A) • x = ψ z • x := by
  let f : Subalgebra.center ℂ A →ₐ[ℂ] Module.End ℂ V :=
    (Algebra.lsmul ℂ ℂ V).comp (Subalgebra.center ℂ A).val
  let s := Algebra.ofId ℂ (Module.End ℂ V)
  let e := AlgEquiv.ofInjectiveField s
  have hf (z : Subalgebra.center ℂ A) : f z ∈ s.range := by
    obtain ⟨c, hc⟩ := hs z
    refine ⟨c, ?_⟩
    ext x
    exact (hc x).symm
  let f' := f.codRestrict s.range hf
  refine ⟨e.symm.toAlgHom.comp f', ?_⟩
  intro z x
  have he := congrArg (fun T : s.range ↦ T.val x) (e.apply_symm_apply (f' z))
  change e.symm (f' z) • x = (z : A) • x at he
  exact he.symm

set_option maxHeartbeats 800000 in
theorem existsUnique_verma_quotient_centralCharacter
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (N : Submodule U (compactLieInducedModule b d))
    (hv : N.mkQ (compactLieInducedGenerator b d 1) ≠ 0) :
    let V := compactLieInducedModule b d ⧸ N
    ∃! ψ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ,
      ∀ (z : Subalgebra.center ℂ U) (x : V), (z : U) • x = ψ z • x := by
  intro V
  let : Nontrivial V := nontrivial_of_ne _ _ hv
  obtain ⟨ψ, hψ⟩ := character_of_scalar_action (verma_quotient_center_scalar h b hb H hc d χ hd N)
  refine ⟨ψ, hψ, fun φ hφ ↦ AlgHom.ext fun z ↦ ?_⟩
  exact smul_left_injective ℂ hv
    ((hφ z (N.mkQ (compactLieInducedGenerator b d 1))).symm.trans
      (hψ z (N.mkQ (compactLieInducedGenerator b d 1))))

end ClassicalFPP.SectionFive
