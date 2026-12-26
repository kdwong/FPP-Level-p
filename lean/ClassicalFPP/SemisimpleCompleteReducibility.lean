import ClassicalFPP.SemisimpleTraceForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.CompleteReducibility
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir

noncomputable section

open LieAlgebra LieModule Module TauCeti

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [AddCommGroup M] [Module ℂ M]
  [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M]

private theorem nontrivial_of_simple (A : Type*) [LieRing A] [LieAlgebra ℂ A]
    [IsSimple ℂ A] : Nontrivial A := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact (IsSimple.non_abelian (R := ℂ) (L := A)
      ⟨fun _ _ ↦ h.elim _ _⟩).elim
  · exact h

/-- On a simple Lie algebra, the trace form of a faithful representation
is a nonzero multiple of the Killing form. -/
private theorem exists_traceForm_eq_smul_killingForm [IsSimple ℂ L]
    (hf : Function.Injective (toEnd ℂ L M)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x y : L, traceForm ℂ L M x y = c * killingForm ℂ L x y := by
  letI := nontrivial_of_simple L
  let B := killingForm ℂ L
  have hB := IsKilling.killingForm_nondegenerate ℂ L
  let f : L →ₗ[ℂ] L := (B.toDual hB).symm.toLinearMap.comp (traceForm ℂ L M)
  have hfB (x y : L) : B (f x) y = traceForm ℂ L M x y :=
    B.apply_toDual_symm_apply (hB := hB) (traceForm ℂ L M x) y
  let g : L →ₗ⁅ℂ,L⁆ L :=
    { toLinearMap := f
      map_lie' := fun {x y} ↦ by
        apply (B.toDual hB).injective
        ext z
        change B (f ⁅x, y⁆) z = B ⁅x, f y⁆ z
        rw [hfB, traceForm_apply_lie_apply', show B ⁅x, f y⁆ z =
          -B (f y) ⁅x, z⁆ from traceForm_apply_lie_apply' ℂ L L x (f y) z, hfB] }
  letI : LieModule.IsIrreducible ℂ L L := LieModule.IsIrreducible.mk
    (fun J hJ ↦ (IsSimple.eq_bot_or_eq_top J).resolve_left hJ)
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul ℂ L L g
  have h (x y : L) : traceForm ℂ L M x y = c * killingForm ℂ L x y := by
    rw [← hfB, show f x = c • x from hc x, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨c, ?_, h⟩
  intro hc₀
  have hzero : traceForm ℂ L M = 0 := by
    ext x y
    simp only [h, hc₀, zero_mul, LinearMap.zero_apply]
  have hnd := traceForm_nondegenerate_of_faithful hf
  rw [hzero, LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_zero] at hnd
  exact top_ne_bot hnd

private theorem representation_casimir_ne_zero [IsSimple ℂ L]
    (hf : Function.Injective (toEnd ℂ L M)) :
    UniversalEnvelopingAlgebra.representation ℂ L M (casimirElement ℂ L) ≠ 0 := by
  classical
  letI := nontrivial_of_simple L
  obtain ⟨c, hc, htrace⟩ := exists_traceForm_eq_smul_killingForm hf
  let b := Module.finBasis ℂ L
  have h :
      LinearMap.trace ℂ M (UniversalEnvelopingAlgebra.representation ℂ L M (casimirElement ℂ L))
        = (Module.finrank ℂ L : ℂ) * c := by
    rw [casimirElement_eq_sum b, map_sum, map_sum]
    simp only [map_mul, UniversalEnvelopingAlgebra.representation_ι, Module.End.mul_eq_comp,
      ← traceForm_apply_apply, htrace, killingForm_killingDualBasis, if_true, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  intro hz
  rw [hz, map_zero] at h
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')) hc) h.symm

/-- The Casimir operator of an ideal commutes with the action of the whole
Lie algebra when the ideal has a complementary ideal. -/
private theorem idealCasimir_lie [IsKilling ℂ L] (I : LieIdeal ℂ L)
    [IsKilling ℂ I] (x : L) (v : M) :
    UniversalEnvelopingAlgebra.representation ℂ I M (casimirElement ℂ I) ⁅x, v⁆ =
      ⁅x, UniversalEnvelopingAlgebra.representation ℂ I M (casimirElement ℂ I) v⁆ := by
  classical
  let J := I.killingCompl
  have hIJ : IsCompl I J := I.isCompl_killingCompl
  have hx : x ∈ I ⊔ J := hIJ.sup_eq_top.symm ▸ LieSubmodule.mem_top x
  obtain ⟨a, ha, b, hb, hab⟩ := (I.mem_sup J x).mp hx
  have hcomm (y : I) : ⁅b, (y : L)⁆ = 0 := by
    have hi : ⁅b, (y : L)⁆ ∈ I := I.lie_mem y.property
    have hj : ⁅b, (y : L)⁆ ∈ J := by
      rw [← lie_skew b (y : L)]
      exact J.neg_mem (J.lie_mem hb)
    have hbot : ⁅b, (y : L)⁆ ∈ (⊥ : LieIdeal ℂ L) := hIJ.inf_eq_bot ▸ ⟨hi, hj⟩
    exact hbot
  have hbcomm (y : I) (w : M) : ⁅(y : L), ⁅b, w⁆⁆ = ⁅b, ⁅(y : L), w⁆⁆ := by
    rw [leibniz_lie b (y : L) w, hcomm y, zero_lie, zero_add]
  have hbΩ :
      UniversalEnvelopingAlgebra.representation ℂ I M (casimirElement ℂ I) ⁅b, v⁆ =
        ⁅b, UniversalEnvelopingAlgebra.representation ℂ I M (casimirElement ℂ I) v⁆ := by
    rw [casimirElement_eq_sum (Module.finBasis ℂ I), map_sum, LinearMap.sum_apply,
      LinearMap.sum_apply, lie_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.representation_ι,
      toEnd_apply_apply]
    let y : I := Module.finBasis ℂ I i
    let z : I := killingDualBasis (Module.finBasis ℂ I) i
    change ⁅(y : L), ⁅(z : L), ⁅b, v⁆⁆⁆ = ⁅b, ⁅(y : L), ⁅(z : L), v⁆⁆⁆
    rw [hbcomm z v, hbcomm y]
  rw [← hab, add_lie, add_lie, map_add, hbΩ]
  exact congrArg (fun y ↦ y + ⁅b, _⁆) (representation_casimirElement_lie (⟨a, ha⟩ : I) v)

/-- Weyl complete reducibility over the complex numbers, in the form
required by the finite-dimensional splitting theorem. -/
theorem semisimple_hasInvariantOutsideIrreducible [IsKilling ℂ L] :
    HasInvariantOutsideIrreducible.{v} ℂ L := by
  classical
  intro V _ _ _ _ _ N hN htriv hact hirr
  letI := hirr
  let ρ := toEnd ℂ L N
  have hρ : ρ.ker ≠ ⊤ := by
    intro htop
    have hzero (x : L) (n : N) : ⁅x, n⁆ = 0 := by
      have hx : x ∈ ρ.ker := htop.symm ▸ LieSubmodule.mem_top x
      exact DFunLike.congr_fun ((ρ.mem_ker).mp hx) n
    obtain ⟨x, v, hv⟩ := hact
    apply hv
    clear hv
    have hperfect : derivedSeries ℂ L 1 = ⊤ := by
      letI : HasCentralRadical ℂ L := ⟨by rw [radical_eq_bot, LieAlgebra.center_eq_bot]⟩
      have h := sup_center_derivedSeries_eq_top ℂ L
      simpa only [LieAlgebra.center_eq_bot, bot_sup_eq] using h
    have hx₀ : x ∈ derivedSeries ℂ L 1 := hperfect.symm ▸ LieSubmodule.mem_top x
    have hx : x ∈ (LieIdeal.toLieSubalgebra ℂ L (derivedSeries ℂ L 1)).toSubmodule := hx₀
    clear hx₀
    rw [coe_derivedSeries_one_eq] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      have ha := congrArg Subtype.val (hzero a ⟨⁅b, v⁆, htriv b v⟩)
      have hb := congrArg Subtype.val (hzero b ⟨⁅a, v⁆, htriv a v⟩)
      rw [lie_lie, show ⁅a, ⁅b, v⁆⁆ = 0 from ha, show ⁅b, ⁅a, v⁆⁆ = 0 from hb, sub_zero]
    | zero => exact zero_lie v
    | add y z _ _ hy hz => rw [add_lie, hy, hz, add_zero]
    | smul c y _ hy => rw [smul_lie, hy, smul_zero]
  obtain ⟨I, hI, hIρ⟩ : ∃ I : LieIdeal ℂ L, IsAtom I ∧ ¬ I ≤ ρ.ker := by
    by_contra! h
    apply hρ
    rw [← top_le_iff, ← IsSemisimple.sSup_atoms_eq_top (R := ℂ) (L := L)]
    exact sSup_le (fun I hI ↦ h I hI)
  letI : IsSimple ℂ I := IsSemisimple.isSimple_of_isAtom I hI
  have hdis : Disjoint I ρ.ker := by
    apply disjoint_iff.mpr
    rcases hI.le_iff.mp (inf_le_left : I ⊓ ρ.ker ≤ I) with h | h
    · exact h
    · exact (hIρ (h ▸ inf_le_right)).elim
  have hf : Function.Injective (toEnd ℂ I N) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hyρ : (y : L) ∈ ρ.ker := ρ.mem_ker.mpr (LinearMap.mem_ker.mp hy)
    exact (show (y : L) ∈ (⊥ : LieIdeal ℂ L) from
      hdis.eq_bot ▸ (show (y : L) ∈ I ⊓ ρ.ker from ⟨y.property, hyρ⟩))
  let Ω := casimirElement ℂ I
  let E := UniversalEnvelopingAlgebra.representation ℂ I V Ω
  let F := UniversalEnvelopingAlgebra.representation ℂ I N Ω
  have hnat (n : N) : (F n : V) = E n := by
    let j : N →ₗ⁅ℂ,I⁆ V :=
      { toLinearMap := N.toSubmodule.subtype
        map_lie' := by intro x n; rfl }
    exact map_representation_casimirElement j n
  have hFN (x : L) (n : N) : F ⁅x, n⁆ = ⁅x, F n⁆ := by
    apply Subtype.ext
    change (F ⁅x, n⁆ : V) = ⁅x, (F n : V)⁆
    rw [hnat, hnat]
    exact idealCasimir_lie I x (n : V)
  let F₀ : N →ₗ⁅ℂ,L⁆ N := { toLinearMap := F, map_lie' := hFN _ _ }
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul ℂ L N F₀
  have hc₀ : c ≠ 0 := by
    intro hz
    apply representation_casimir_ne_zero hf
    apply LinearMap.ext
    intro n
    change F₀ n = 0
    exact (hc n).trans (by rw [hz, zero_smul])
  have hinj (v : V) (hv : v ∈ N) (hz : E v = 0) : v = 0 := by
    let n : N := ⟨v, hv⟩
    have hn : F n = 0 := Subtype.ext ((hnat n).trans hz)
    have hcn : c • n = 0 := (hc n).symm.trans hn
    exact congrArg Subtype.val ((smul_eq_zero.mp hcn).resolve_left hc₀)
  have hrange (v : V) : E v ∈ N := by
    change (UniversalEnvelopingAlgebra.representation ℂ I V (casimirElement ℂ I)) v ∈ N
    rw [casimirElement_eq_sum (Module.finBasis ℂ I), map_sum, LinearMap.sum_apply]
    apply N.toSubmodule.sum_mem
    intro i _
    simp only [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.representation_ι,
      toEnd_apply_apply]
    exact htriv _ _
  have hnotinj : ¬ Function.Injective E := by
    intro hi
    apply hN
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.top_toSubmodule, eq_top_iff]
    intro v _
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.mp hi v
    exact hrange w
  obtain ⟨v, hz, hv⟩ := (Submodule.ne_bot_iff _).mp
    (fun hk ↦ hnotinj (LinearMap.ker_eq_bot.mp hk))
  refine ⟨v, fun h ↦ hv (hinj v h hz), fun x ↦ hinj _ (htriv x v) ?_⟩
  change UniversalEnvelopingAlgebra.representation ℂ I V (casimirElement ℂ I) ⁅x, v⁆ = 0
  rw [idealCasimir_lie, show E v = 0 from hz, lie_zero]

end ClassicalFPP
