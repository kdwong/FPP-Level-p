import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Intertwining

/-! Compact multiplicities for the algebraic intertwining operators in
Proposition 4.10. -/

noncomputable section

open Representation
open scoped BigOperators MonoidAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

/-- A nonzero transition scalar on a one-dimensional source multiplicity
gives injectivity on the full multiplicity space. -/
theorem compactPostcomp_injective_of_transition
    {K F V W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (A : ρ.IntertwiningMap σ) (i : τ.IntertwiningMap ρ) (j : τ.IntertwiningMap σ)
    (hdim : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (hi : i ≠ 0) (hj : j ≠ 0) (a : ℂ) (ha : a ≠ 0) (h : A.comp i = a • j) :
    Function.Injective (IntertwiningMap.llcomp τ ρ σ A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp hdim f
  rw [map_smul, ← IntertwiningMap.comp_def, h, smul_smul, smul_eq_zero] at hf
  exact (smul_eq_zero).2
    (Or.inl ((mul_eq_zero.mp (hf.resolve_right hj)).resolve_right ha))

/-- A positive gap beyond the transition constant makes the rational
transition coefficient nonzero on the compact multiplicity space. -/
theorem compactPostcomp_injective_of_strictGap
    {K F V W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (A : ρ.IntertwiningMap σ) (i : τ.IntertwiningMap ρ) (j : τ.IntertwiningMap σ)
    (hdim : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (hi : i ≠ 0) (hj : j ≠ 0) (u κ : ℝ) (hκ : 0 ≤ κ) (hgap : κ < u)
    (h : A.comp i = (((u - κ) / (u + κ) : ℝ) : ℂ) • j) :
    Function.Injective (IntertwiningMap.llcomp τ ρ σ A) := by
  have hden : 0 < u + κ := add_pos_of_pos_of_nonneg (hκ.trans_lt hgap) hκ
  have ha : (u - κ) / (u + κ) ≠ 0 := ne_of_gt (div_pos (sub_pos.mpr hgap) hden)
  exact compactPostcomp_injective_of_transition τ ρ σ A i j hdim hi hj _
    (fun hz ↦ ha (Complex.ofReal_injective (hz.trans Complex.ofReal_zero.symm))) h
/-- The restrictions of a compact type to its constituent representations
determine every map from that type. Injectivity on each constituent
multiplicity therefore gives injectivity on the restricted type. -/
theorem compactPostcomp_injective_of_spanning
    {K I F V W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (A : ρ.IntertwiningMap σ) (β : ∀ i, Representation ℂ K (E i))
    (b : ∀ i, (β i).IntertwiningMap τ)
    (hspan : (⨆ i, (b i).toLinearMap.range) = ⊤)
    (hA : ∀ i, Function.Injective (IntertwiningMap.llcomp (β i) ρ σ A)) :
    Function.Injective (IntertwiningMap.llcomp τ ρ σ A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hz (i : I) : f.comp (b i) = 0 := by
    apply (hA i)
    rw [map_zero]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun T : τ.IntertwiningMap σ ↦ T (b i x)) hf
  have hker : f.toLinearMap.ker = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact iSup_le fun i y hy ↦ by
      obtain ⟨x, rfl⟩ := hy
      exact congrArg (fun T : (β i).IntertwiningMap ρ ↦ T x) (hz i)
  exact Representation.IntertwiningMap.ext (LinearMap.ker_eq_top.mp hker)

/-- To prove injectivity on a compact multiplicity space, it suffices to
test the irreducible constituents of the restriction of its compact type.
For a given map only the constituents on which its restriction is nonzero
enter the test. -/
theorem compactPostcomp_injective_of_atomic_branching
    {K F V W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) [IsSemisimpleRepresentation τ]
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W) (A : ρ.IntertwiningMap σ)
    (hA : ∀ (f : τ.IntertwiningMap ρ) (U : Subrepresentation τ), IsAtom U →
      (∃ x ∈ U.toSubmodule, f x ≠ 0) → ∃ x ∈ U.toSubmodule, A (f x) ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp τ ρ σ A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let R : Subrepresentation τ := ⟨f.toLinearMap.ker, fun k x hx ↦ by
    change f (τ k x) = 0
    rw [f.isIntertwining]
    change ρ k (f x) = 0
    have hzero : f x = 0 := LinearMap.mem_ker.mp hx
    rw [hzero, map_zero]⟩
  let E := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := τ)
  let : IsSemisimpleModule ℂ[K] τ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule τ).mp inferInstance
  have hR : (⊤ : Subrepresentation τ) ≤ R := by
    apply E.le_iff_le.mp
    rw [← sSup_atoms_le_eq (E ⊤)]
    apply sSup_le
    intro U hU
    have he : IsAtom (E.symm U) := (E.symm.isAtom_iff U).mpr hU.1
    have hle : E.symm U ≤ R := by
      intro x hx
      change f x = 0
      by_contra hn
      obtain ⟨y, _, hy⟩ := hA f (E.symm U) he ⟨x, hx, hn⟩
      exact hy (congrArg (fun T : τ.IntertwiningMap σ ↦ T y) hf)
    exact (E.apply_symm_apply U).symm.le.trans (E.monotone hle)
  have htop : R = ⊤ := top_unique hR
  exact Representation.IntertwiningMap.ext (LinearMap.ker_eq_top.mp (congrArg Subrepresentation.toSubmodule htop))

/-- The algebraic comparison of the two compact evaluations transports
injectivity on the local constituent multiplicities to the ambient
factor. The comparison is the compact-multiplicity form of the
Knapp--Stein restriction identity. -/
theorem algebraicCompactFactor_injective
    {K I F V W N P : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (A : ρ.IntertwiningMap σ) (β : ∀ i, Representation ℂ K (E i))
    (b : ∀ i, (β i).IntertwiningMap τ)
    (hspan : (⨆ i, (b i).toLinearMap.range) = ⊤)
    (hA : ∀ i, Function.Injective (IntertwiningMap.llcomp (β i) ρ σ A))
    (e : N ≃ₗ[ℂ] (τ.IntertwiningMap ρ)) (e' : P ≃ₗ[ℂ] (τ.IntertwiningMap σ))
    (F₀ : N →ₗ[ℂ] P)
    (hF : e'.toLinearMap.comp F₀ = (IntertwiningMap.llcomp τ ρ σ A).comp e.toLinearMap) :
    Function.Injective F₀ := by
  intro x y hx
  apply e.injective
  apply compactPostcomp_injective_of_spanning τ ρ σ A β b hspan hA
  have h (z : N) : e' (F₀ z) = IntertwiningMap.llcomp τ ρ σ A (e z) :=
    LinearMap.congr_fun hF z
  rw [← h x, ← h y, hx]

/-- The restriction identity for a rank-one factor transports local
injectivity to the ambient compact multiplicity. Only local constituents
on which the restricted map is nonzero enter the test. Evaluation at the
identity separates the maps from the ambient compact type. -/
theorem compactWallFactor_injective_of_restriction
    {K L F S T U V E : Type*} [Group K] [Group L]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (i : L →* K) (τ : Representation ℂ K F)
    (π : Representation ℂ K S) (π' : Representation ℂ K T)
    (ρ : Representation ℂ L U) (ρ' : Representation ℂ L V)
    [IsSemisimpleRepresentation (τ.comp i)]
    (R : IntertwiningMap (π.comp i) ρ) (R' : IntertwiningMap (π'.comp i) ρ')
    (A : π.IntertwiningMap π') (B : ρ.IntertwiningMap ρ')
    (ε : S →ₗ[ℂ] E) (ε₀ : U →ₗ[ℂ] E)
    (heval : ε₀.comp R.toLinearMap = ε)
    (hsep : ∀ f : τ.IntertwiningMap π, (∀ v, ε (f v) = 0) → f = 0)
    (hKS : ∀ s, R' (A s) = B (R s))
    (hlocal : ∀ (f : IntertwiningMap (τ.comp i) ρ) (W : Subrepresentation (τ.comp i)),
      IsAtom W → (∃ x ∈ W.toSubmodule, f x ≠ 0) → ∃ x ∈ W.toSubmodule, B (f x) ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp τ π π' A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let f₀ : IntertwiningMap (τ.comp i) (π.comp i) :=
    ⟨f.toLinearMap, fun l ↦ f.isIntertwining' (i l)⟩
  have hz : R.comp f₀ = 0 := by
    apply compactPostcomp_injective_of_atomic_branching (τ.comp i) ρ ρ' B hlocal
    rw [map_zero]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change B (R (f x)) = 0
    rw [← hKS, show A (f x) = 0 from congrArg (fun g : τ.IntertwiningMap π' ↦ g x) hf, map_zero]
  apply hsep f
  intro x
  have hx : R (f x) = 0 :=
    congrArg (fun g : IntertwiningMap (τ.comp i) ρ ↦ g x) hz
  rw [← heval]
  change ε₀ (R (f x)) = 0
  rw [hx, map_zero]

/-- For a refinement of the parabolic grading, the positive roots
separate into the roots positive for the coarser grading and the
positive roots in its Levi. The algebraic half-sums therefore add. -/
theorem relative_halfSum_add
    {B V : Type*} [Fintype B] [AddCommGroup V] [Module ℂ V]
    (fine coarse : B → ℝ) (root : B → V)
    (href : ∀ b, 0 < coarse b → 0 < fine b)
    (hcompat : ∀ b, 0 < fine b → 0 ≤ coarse b) :
    (1 / 2 : ℂ) • (∑ b ∈ Finset.univ.filter (fun b ↦ 0 < fine b), root b) =
      (1 / 2 : ℂ) • (∑ b ∈ Finset.univ.filter (fun b ↦ 0 < coarse b), root b) +
      (1 / 2 : ℂ) • (∑ b ∈ Finset.univ.filter (fun b ↦ coarse b = 0 ∧ 0 < fine b), root b) := by
  classical
  let C := Finset.univ.filter (fun b ↦ 0 < coarse b)
  let R := Finset.univ.filter (fun b ↦ coarse b = 0 ∧ 0 < fine b)
  have hset : Finset.univ.filter (fun b ↦ 0 < fine b) = C ∪ R := by
    ext b
    simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hb
      rcases lt_or_eq_of_le (hcompat b hb) with hp | hz
      · exact Or.inl hp
      · exact Or.inr ⟨hz.symm, hb⟩
    · rintro (hb | ⟨_, hb⟩)
      · exact href b hb
      · exact hb
  have hdisj : Disjoint C R := Finset.disjoint_left.mpr fun b hc hr ↦
    (ne_of_gt (Finset.mem_filter.mp hc).2) (Finset.mem_filter.mp hr).2.1
  rw [hset, Finset.sum_union hdisj, smul_add]

/-- Twisting both Lie actions by the same scalar functional leaves the
intertwining equation unchanged. -/
theorem intertwines_common_scalar_twist_iff
    {L V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : L → Module.End ℂ V) (σ : L → Module.End ℂ W)
    (χ : L → ℂ) (A : V →ₗ[ℂ] W) :
    (∀ X, A.comp (ρ X + χ X • LinearMap.id) =
      (σ X + χ X • LinearMap.id).comp A) ↔
      ∀ X, A.comp (ρ X) = (σ X).comp A := by
  have h₁ (X : L) : A.comp (ρ X + χ X • LinearMap.id) = A.comp (ρ X) + χ X • A := by
    ext v
    simp
  have h₂ (X : L) : (σ X + χ X • LinearMap.id).comp A = (σ X).comp A + χ X • A := by
    ext v
    simp
  simp only [h₁, h₂, add_right_cancel_iff]
end ClassicalFPP.SectionFour