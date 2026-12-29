import SharedGK.Modules.Basic
import SharedGK.LieInduction.Lie
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! Exactness of Lie induction and preservation of injectives by Lie restriction. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type} [Group K] {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {H : LieSubalgebra ℂ g}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (d : H →ₗ⁅ℂ⁆ Module.End ℂ V)
local notation "M" => compactLieInducedModule H d

/-- An endomorphism commuting with the Lie action which fixes all inducing vectors
is the identity on the whole induced module. -/
theorem induced_eq_id (f : M →ₗ[ℂ] M)
    (hf : ∀ (x : g) v, f (UniversalEnvelopingAlgebra.ι ℂ x • v) =
      UniversalEnvelopingAlgebra.ι ℂ x • f v)
    (hg : ∀ v, f (compactLieInducedGenerator H d v) = compactLieInducedGenerator H d v) :
    f = LinearMap.id := by
  have hs := TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul f hf
  apply LinearMap.ext
  intro v
  change f v = v
  have hv : v ∈ Submodule.span (UniversalEnvelopingAlgebra ℂ g)
      (Set.range (compactLieInducedGenerator H d)) := by
    rw [compactLieInducedGenerator_span]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact hg v
  | zero => exact map_zero f
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [hs, hx]

end

namespace HarishChandraPair.Stable
variable (h : P.Stable H)
local notation "F" => h.induce

theorem induce_generator {Z W : GK.{0} h.pair} (f : Z ⟶ W) (v : Z.V) :
    GK.linear ((F).map f) (compactLieInducedGenerator H Z.lieAction v) =
      compactLieInducedGenerator H W.lieAction (GK.linear f v) := by
  have he := (h.inductionHom Z (h.inducedSpace W)).apply_symm_apply
    (f ≫ h.inductionHom W (h.inducedSpace W) (𝟙 _))
  exact LinearMap.congr_fun (congrArg (fun k : Z ⟶ h.restrict.obj (h.inducedSpace W) ↦
    GK.linear k) he) v

set_option maxHeartbeats 640000 in
/-- In relative PBW coordinates induction acts coefficient by coefficient. -/
theorem induction_preservesMonomorphisms : (F).PreservesMonomorphisms := by
  classical
  constructor
  intro Z W f hf
  let _ := hf
  obtain ⟨N, hN⟩ := H.toSubmodule.exists_isCompl
  let I := Module.Free.ChooseBasisIndex ℂ N
  let J := Module.Free.ChooseBasisIndex ℂ H
  let b := Module.Free.chooseBasis ℂ N
  let e := Module.Free.chooseBasis ℂ H
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨E, hE, _⟩ := exists_compactLieInduced_PBW_equiv H Z.lieAction N hN.symm b e
  obtain ⟨G, hG, _⟩ := exists_compactLieInduced_PBW_equiv H W.lieAction N hN.symm b e
  let L : compactLieInducedModule H Z.lieAction →ₗ[ℂ] compactLieInducedModule H W.lieAction :=
    GK.linear ((F).map f)
  have hL := TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul L
    (fun x v ↦ GK.lie ((F).map f) x v)
  let A := Finsupp.mapRange.linearMap (α := I →₀ ℕ) (GK.linear f)
  have hA : (G.toLinearMap.comp L).comp E.symm.toLinearMap = A := by
    apply Finsupp.lhom_ext
    intro α v
    let m := TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ g
      (fun i ↦ (b i : g)) (α.toMultiset.sort (· ≤ ·))
    have hE' : E.symm (Finsupp.single α v) = m • compactLieInducedGenerator H Z.lieAction v :=
      E.symm_apply_eq.mpr (hE α v).symm
    have hmap : L (compactLieInducedGenerator H Z.lieAction v) =
        compactLieInducedGenerator H W.lieAction (GK.linear f v) :=
      h.induce_generator f v
    change G (L (E.symm (Finsupp.single α v))) = A (Finsupp.single α v)
    rw [hE', hL, hmap, hG]
    simp [A, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  have hcoord (t : compactLieInducedModule H Z.lieAction) : G (L t) = A (E t) := by
    have h := LinearMap.congr_fun hA (E t)
    change G (L (E.symm (E t))) = A (E t) at h
    rw [E.symm_apply_apply] at h
    exact h
  apply (GK.underlying P).mono_of_mono_map
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  apply E.injective
  ext α
  apply GK.injective f
  have he := (hcoord x).symm.trans ((congrArg G hxy).trans (hcoord y))
  exact DFunLike.congr_fun he α

/-- Restriction to a stable Lie subalgebra preserves injective objects. -/
theorem restriction_preservesInjectives : h.restrict.PreservesInjectiveObjects := by
  let _ := h.induction_preservesMonomorphisms
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    h.inductionAdjunction

end HarishChandraPair.Stable
end Langlands.RealCoveringGroups
