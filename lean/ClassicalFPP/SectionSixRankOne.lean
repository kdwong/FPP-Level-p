import ClassicalFPP.SectionSixLocalFibre
import ClassicalFPP.SectionSixRaisedEntry
import Mathlib.Analysis.Meromorphic.NormalForm

/-! Regularity and injectivity on the entire detecting multiplicity space. -/

noncomputable section
open Module Filter Representation
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)} {M N : Type}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

variable {K T : Type} [Group K] [AddCommGroup T] [Module ℂ T]
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K T} {n : ℕ}
  {S : Subrepresentation (α.tprod (R.columnRepresentation β n))}

/-- Compact coefficient identities for a normalized local intertwiner.
The nonzero constant phases of the two compact identifications are
incorporated in the target functionals. The data specify compact
branching, normalization on the first degree and the local Lie
intertwiner on the second. -/
structure Transition (w : R.Wall I) (α : Representation ℂ K R.LargeSpace)
    (β : Representation ℂ K R.SmallSpace) (τ : Representation ℂ K T) (A : ℂ → M →ₗ[ℂ] N) (u : ℂ) where
  ι : Type
  degree : ι → ℕ
  fibre : ∀ i, w.LocalFibre α β τ (degree i)
  source : ι → Dual ℂ M
  target : ι → Dual ℂ N
  separate : ∀ m, (∀ i, source i m = 0) → m = 0
  complete : ∀ n, (∀ i, target i n = 0) → n = 0
  normal : ∀ i m, MeromorphicNFAt (fun z ↦ target i (A z m)) u
  lowest : ∀ i, degree i = w.firstDegree → ∀ m,
    ∀ᶠ z in 𝓝[≠] u, target i (A z m) = source i m
  raised : ∀ i, degree i = w.secondDegree → w.firstDegree ≠ w.secondDegree → ∀ m,
    ∀ᶠ z in 𝓝[≠] u, w.RaisedEntry z (source i m) (target i (A z m))

namespace Transition

variable {w : R.Wall I} {A : ℂ → M →ₗ[ℂ] N}
  {t : ℝ} (F : Transition w α β τ A (w.parameter t : ℂ))

variable [IsIrreducible τ]

theorem coefficient (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation)
    (H : R.Admissible I) (ht : 0 ≤ t) (i : F.ι) (m : M) :
    AnalyticAt ℂ (fun z ↦ F.target i (A z m)) (w.parameter t : ℂ) ∧
    F.target i (A (w.parameter t : ℂ) m) =
      w.scalar (F.degree i) (w.parameter t : ℂ) * F.source i m := by
  have hcon := Wall.local_contributes S ho (F.fibre i)
  let u := (w.parameter t : ℂ)
  have hd : u + w.threshold ≠ 0 := by
    have h : 0 < w.parameter t + w.threshold := by
      linarith [w.beyond H ht, w.threshold_nonneg]
    unfold u
    exact_mod_cast h.ne'
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] u, z + (w.threshold : ℂ) ≠ 0 :=
    ((continuousAt_id.add continuousAt_const).eventually_ne hd).filter_mono nhdsWithin_le_nhds
  have hg : (fun z ↦ F.target i (A z m)) =ᶠ[𝓝[≠] u]
      (fun z ↦ w.scalar (F.degree i) z * F.source i m) := by
    rcases Wall.degrees hcon with h | ⟨h, hne'⟩
    · filter_upwards [F.lowest i h m] with z hz
      simpa only [Wall.scalar, h, if_true, one_mul] using hz
    filter_upwards [F.raised i h hne' m, hne] with z hr hz
    rw [Wall.scalar, if_neg (show F.degree i ≠ w.firstDegree by rw [h]; exact hne'.symm),
      div_mul_eq_mul_div, eq_div_iff hz, mul_comm _ (z + _)]
    exact hr.coefficient hz
  have ha : AnalyticAt ℂ (fun z ↦ w.scalar (F.degree i) z * F.source i m) u :=
    ((Wall.scalar_regular hcon H ht).1).mul analyticAt_const
  have he := ((F.normal i m).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    ha.meromorphicNFAt).mp hg
  exact ⟨ha.congr he.symm, he.eq_of_nhds⟩

include F in
theorem injective (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation)
    (H : R.Admissible I) (ht : 0 ≤ t) :
    Function.Injective (A (w.parameter t : ℂ)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  apply F.separate
  intro i
  have hcon := Wall.local_contributes S ho (F.fibre i)
  have h := (F.coefficient ho H ht i m).2
  rw [hm, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Wall.scalar_regular hcon H ht).2

end Transition

/-- Composition of the local factors and compact changes of coordinates.
The source and target may vary at every stage. -/
inductive MovingFactors (R : IntegralDatum) (I : Finset (Fin R.f))
    (α : Representation ℂ K R.LargeSpace) (β : Representation ℂ K R.SmallSpace)
    (τ : Representation ℂ K T) (t : ℝ) :
    {M N : Type} → [AddCommGroup M] → [Module ℂ M] → [AddCommGroup N] → [Module ℂ N] →
    (M →ₗ[ℂ] N) → Prop where
  | change {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (e : M ≃ₗ[ℂ] N) : MovingFactors R I α β τ t e.toLinearMap
  | factor {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (w : R.Wall I) (A : ℂ → M →ₗ[ℂ] N) (F : Transition w α β τ A (w.parameter t : ℂ)) :
      MovingFactors R I α β τ t (A (w.parameter t : ℂ))
  | comp {M N L : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      [AddCommGroup L] [Module ℂ L] {f : M →ₗ[ℂ] N} {g : N →ₗ[ℂ] L}
      (hf : MovingFactors R I α β τ t f) (hg : MovingFactors R I α β τ t g) :
      MovingFactors R I α β τ t (g.comp f)

theorem MovingFactors.injective [IsIrreducible τ] {t : ℝ} {A : M →ₗ[ℂ] N}
    (h : R.MovingFactors I α β τ t A)
    (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation) (H : R.Admissible I) (ht : 0 ≤ t) :
    Function.Injective A := by
  induction h with
  | change e => exact e.injective
  | factor _ _ F => exact F.injective ho H ht
  | comp _ _ ih₁ ih₂ => exact ih₂.comp ih₁

end ClassicalFPP.SectionSix.IntegralDatum
