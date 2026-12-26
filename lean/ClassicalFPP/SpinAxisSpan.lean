import ClassicalFPP.SpinAxis
import ClassicalFPP.CliffordAxisBasis
import ClassicalFPP.SpinResidualWords
import ClassicalFPP.SpinOddAction
import Mathlib.RepresentationTheory.Irreducible

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Representation CliffordAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I]
  {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) (i₀ : I)

/-- Averaging an endomorphism by the normalized axis involution. -/
def axisAverage : Module.End ℂ X →ₗ[ℂ] Module.End ℂ X :=
  (1 / 2 : ℂ) • (LinearMap.id +
    (LinearMap.mulRight ℂ (axisInvolution F i₀)).comp (LinearMap.mulLeft ℂ (axisInvolution F i₀)))

theorem axisAverage_eq_self (T : Module.End ℂ X) (hT : Commute (axisInvolution F i₀) T) :
    axisAverage F i₀ T = T := by
  change (1 / 2 : ℂ) • (T + axisInvolution F i₀ * T * axisInvolution F i₀) = T
  rw [hT.eq, mul_assoc, axisInvolution_sq, mul_one, ← two_smul ℂ T, smul_smul]
  norm_num

theorem axisAverage_eq_zero (T : Module.End ℂ X) (hT : axisInvolution F i₀ * T = -(T * axisInvolution F i₀)) :
    axisAverage F i₀ T = 0 := by
  change (1 / 2 : ℂ) • (T + axisInvolution F i₀ * T * axisInvolution F i₀) = 0
  rw [hT, neg_mul, mul_assoc, axisInvolution_sq, mul_one, add_neg_cancel, smul_zero]

variable [LinearOrder I]

/-- Every endomorphism commuting with the axis lies in the span of actual residual Spin operators. -/
theorem mem_residual_span_of_axis_commute
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
    (T : Module.End ℂ X) (hT : Commute (axisInvolution F i₀) T) :
    T ∈ Submodule.span ℂ (Set.range ((fullRepresentation F).comp (residualInclusion i₀))) := by
  classical
  let A := F.comp (CliffordAlgebra.even (form I)).val
  let B := complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho
  let S := Submodule.span ℂ (Set.range ((fullRepresentation F).comp (residualInclusion i₀)))
  let L := (axisAverage F i₀).comp A.toLinearMap
  have hB : ⊤ ≤ S.comap L := by
    rw [← B.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    change axisAverage F i₀ (A (B s)) ∈ S
    by_cases hi : i₀ ∈ s.val
    · have hc := evenBasis_coordinate_anticommute F i₀ s hi
      change coordinate F i₀ * F (B s).val = -(F (B s).val * coordinate F i₀) at hc
      have hanti : axisInvolution F i₀ * A (B s) = -(A (B s) * axisInvolution F i₀) := by
        change (-Complex.I • coordinate F i₀) * F (B s).val =
          -(F (B s).val * (-Complex.I • coordinate F i₀))
        simp only [smul_mul_assoc, mul_smul_comm, hc, smul_neg]
      rw [axisAverage_eq_zero F i₀ _ hanti]
      exact S.zero_mem
    · obtain ⟨g, hg⟩ := exists_residual_basisWord i₀ s hi
      have heq : A (B s) = fullRepresentation F (residualInclusion i₀ g) := congrArg A hg.symm
      rw [heq, axisAverage_eq_self F i₀ _ (axisInvolution_commute_representation F i₀ g)]
      exact Submodule.subset_span ⟨g, rfl⟩
  have havg : axisAverage F i₀ T ∈ S := by
    obtain ⟨a, rfl⟩ := hF T
    change L a ∈ S
    exact hB (Submodule.mem_top)
  rwa [axisAverage_eq_self F i₀ T hT] at havg

theorem axisInvolution_mem_residual_span
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val)) :
    axisInvolution F i₀ ∈ Submodule.span ℂ
      (Set.range ((fullRepresentation F).comp (residualInclusion i₀))) :=
  mem_residual_span_of_axis_commute F i₀ hF _ (Commute.refl _)

/-- Residual Spin operators span every endomorphism of either axis eigenspace. -/
theorem axisSubrepresentation_span
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
    (ε : ℂ) (hε : ε * ε = 1) :
    Submodule.span ℂ (Set.range (axisSubrepresentation F i₀ ε).toRepresentation) = ⊤ := by
  let P := axisInvolution F i₀
  let hP := axisInvolution_sq F i₀
  let q := involutionCompression P hP ε hε
  let S := Submodule.span ℂ (Set.range (axisSubrepresentation F i₀ ε).toRepresentation)
  have hq : Submodule.span ℂ (Set.range ((fullRepresentation F).comp (residualInclusion i₀))) ≤
      S.comap q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change q (fullRepresentation F (residualInclusion i₀ g)) ∈ S
    rw [show q (fullRepresentation F (residualInclusion i₀ g)) =
      (axisSubrepresentation F i₀ ε).toRepresentation g from axisCompression_representation F i₀ ε hε g]
    exact Submodule.subset_span ⟨g, rfl⟩
  change S = ⊤
  apply top_unique
  intro T _
  let E := volumeEndHomEquiv P hP ε ε hε
  let U := E.symm T
  have hc : Commute P U.val := by
    obtain ⟨hr, hl⟩ := (mem_volumeHomSubmodule P ε ε U.val).mp U.property
    exact hl.trans hr.symm
  have hmem : q U.val ∈ S := hq (mem_residual_span_of_axis_commute F i₀ hF U.val hc)
  have heq : q U.val = T := (involutionCompression_extension P hP ε hε U).trans (E.apply_symm_apply T)
  rwa [heq] at hmem

theorem axisSubrepresentation_irreducible [Nontrivial I] [Nontrivial X]
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
    (ε : ℂ) (hε : ε * ε = 1) : IsIrreducible (axisSubrepresentation F i₀ ε).toRepresentation := by
  let := axisSubrepresentation_nontrivial F i₀ ε hε
  exact irreducible_of_span_endomorphisms_eq_top _ (axisSubrepresentation_span F i₀ hF ε hε)

theorem axisSubrepresentation_end_finrank [Nontrivial I] [Nontrivial X] [FiniteDimensional ℂ X]
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
    (ε : ℂ) (hε : ε * ε = 1) :
    Module.finrank ℂ (IntertwiningMap (axisSubrepresentation F i₀ ε).toRepresentation
      (axisSubrepresentation F i₀ ε).toRepresentation) = 1 := by
  let := axisSubrepresentation_irreducible F i₀ hF ε hε
  exact IsIrreducible.finrank_intertwiningMap_self _

/-- Distinct axis eigenvalues admit no residual intertwiner. -/
theorem axisSubrepresentation_hom_eq_zero_of_ne
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
    (ε η : ℂ) (hε : ε * ε = 1) (hη : η * η = 1) (hne : ε ≠ η)
    (f : IntertwiningMap (axisSubrepresentation F i₀ ε).toRepresentation
      (axisSubrepresentation F i₀ η).toRepresentation) : f = 0 := by
  let P := axisInvolution F i₀
  let hP := axisInvolution_sq F i₀
  let q := involutionCompression P hP ε hε
  let q' := involutionCompression P hP η hη
  have hspan : ∀ T ∈ Submodule.span ℂ (Set.range ((fullRepresentation F).comp (residualInclusion i₀))),
      ∀ v, f (q T v) = q' T (f v) := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨g, rfl⟩ := hT
      intro v
      change f (q (fullRepresentation F (residualInclusion i₀ g)) v) =
        q' (fullRepresentation F (residualInclusion i₀ g)) (f v)
      rw [show q (fullRepresentation F (residualInclusion i₀ g)) =
          (axisSubrepresentation F i₀ ε).toRepresentation g from axisCompression_representation F i₀ ε hε g,
        show q' (fullRepresentation F (residualInclusion i₀ g)) =
          (axisSubrepresentation F i₀ η).toRepresentation g from
            axisCompression_representation F i₀ η hη g]
      exact f.isIntertwining _ _ g v
    | zero => intro v; simp only [map_zero, LinearMap.zero_apply]
    | add T U _ _ hT hU =>
      intro v
      simp only [map_add, LinearMap.add_apply, hT v, hU v]
    | smul a T _ hT =>
      intro v
      simp only [map_smul, LinearMap.smul_apply, hT v]
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h := hspan P (axisInvolution_mem_residual_span F i₀ hF) v
  change f (involutionCompression P hP ε hε P v) =
    involutionCompression P hP η hη P (f v) at h
  simp only [involutionCompression_involution, LinearMap.smul_apply, Module.End.one_apply, map_smul] at h
  have hz : (ε - η) • f v = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr h
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- The two residual constituents are inequivalent, with every cross-intertwiner zero. -/
theorem axisSubrepresentation_cross_eq_zero
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
    (ε : ℂ) (hε : ε * ε = 1)
    (f : IntertwiningMap (axisSubrepresentation F i₀ ε).toRepresentation
      (axisSubrepresentation F i₀ (-ε)).toRepresentation) : f = 0 := by
  have hε₀ : ε ≠ 0 := by intro h; simp [h] at hε
  exact axisSubrepresentation_hom_eq_zero_of_ne F i₀ hF ε (-ε) hε (by simpa using hε)
    (fun h ↦ hε₀ (CharZero.neg_eq_self_iff.mp h.symm)) f

theorem axisProjectionIntertwiner_ne_zero [Nontrivial I] [Nontrivial X]
    (ε : ℂ) (hε : ε * ε = 1) : axisProjectionIntertwiner F i₀ ε hε ≠ 0 := by
  let := axisSubrepresentation_nontrivial F i₀ ε hε
  obtain ⟨v, hv⟩ := exists_ne (0 : (axisSubrepresentation F i₀ ε).toSubmodule)
  obtain ⟨x, hx⟩ := axisProjectionIntertwiner_surjective F i₀ ε hε v
  intro h
  apply hv
  rw [← hx]
  exact congrArg (fun T : IntertwiningMap ((fullRepresentation F).comp (residualInclusion i₀))
    (axisSubrepresentation F i₀ ε).toRepresentation ↦ T x) h

private local instance finiteStandardSpace (J : Type) [Fintype J] : Module.Finite ℂ (standardSpace J) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card J / 2))).ExteriorAlgebra

theorem oddCliffordAction_even_surjective (ho : Odd (Fintype.card I)) :
    Function.Surjective ((oddCliffordAction ho).comp (CliffordAlgebra.even (form I)).val) := by
  intro T
  obtain ⟨a, ha⟩ := (oddCliffordEquiv ho).surjective T
  exact ⟨a, (oddCliffordAction_even ho a).trans ha⟩

theorem odd_residual_irreducible [Nontrivial I] (ho : Odd (Fintype.card I))
    (i₀ : I) (ε : ℂ) (hε : ε * ε = 1) :
    IsIrreducible (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation :=
  axisSubrepresentation_irreducible (oddCliffordAction ho) i₀ (oddCliffordAction_even_surjective ho) ε hε

theorem odd_residual_cross_eq_zero (ho : Odd (Fintype.card I)) (i₀ : I) (ε : ℂ) (hε : ε * ε = 1)
    (f : IntertwiningMap (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation
      (axisSubrepresentation (oddCliffordAction ho) i₀ (-ε)).toRepresentation) : f = 0 :=
  axisSubrepresentation_cross_eq_zero (oddCliffordAction ho) i₀ (oddCliffordAction_even_surjective ho) ε hε f

theorem odd_residual_end_finrank [Nontrivial I] (ho : Odd (Fintype.card I))
    (i₀ : I) (ε : ℂ) (hε : ε * ε = 1) :
    Module.finrank ℂ (IntertwiningMap (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation
      (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation) = 1 :=
  axisSubrepresentation_end_finrank (oddCliffordAction ho) i₀ (oddCliffordAction_even_surjective ho) ε hε

end ClassicalFPP.SpinClifford
