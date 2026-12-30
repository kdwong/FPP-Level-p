import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeHom
import Mathlib.Tactic.Module

noncomputable section

open Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  (P : Module.End ℂ X) (hP : P * P = 1) (ε : ℂ) (hε : ε * ε = 1)

/-- The eigenspace projector obtained from the existing extension of eigenspace endomorphisms. -/
def involutionProjection : X →ₗ[ℂ] P.eigenspace ε := by
  let T := (volumeEndHomEquiv P hP ε ε hε).symm (LinearMap.id)
  exact T.val.codRestrict _ (fun x ↦ Module.End.mem_eigenspace_iff.mpr
    (LinearMap.congr_fun ((mem_volumeHomSubmodule P ε ε T.val).mp T.property).2 x))

@[simp] theorem involutionProjection_val (x : X) :
    (involutionProjection P hP ε hε x).val = (1 / 2 : ℂ) • (x + ε • P x) := rfl

@[simp] theorem involutionProjection_coe (x : P.eigenspace ε) :
    involutionProjection P hP ε hε x.val = x :=
  LinearMap.congr_fun ((volumeEndHomEquiv P hP ε ε hε).apply_symm_apply LinearMap.id) x

theorem involutionProjection_surjective : Function.Surjective (involutionProjection P hP ε hε) :=
  fun x ↦ ⟨x.val, involutionProjection_coe P hP ε hε x⟩

theorem involutionProjection_involution (x : X) :
    involutionProjection P hP ε hε (P x) = ε • involutionProjection P hP ε hε x := by
  apply Subtype.ext
  let T := (volumeEndHomEquiv P hP ε ε hε).symm (LinearMap.id)
  exact LinearMap.congr_fun ((mem_volumeHomSubmodule P ε ε T.val).mp T.property).1 x

theorem involutionProjection_add_opposite (x : X) :
    (involutionProjection P hP ε hε x).val +
      (involutionProjection P hP (-ε) (by simpa using hε) x).val = x := by
  simp only [involutionProjection_val, neg_smul]
  module

theorem involutionProjection_opposite (x : P.eigenspace (-ε)) :
    involutionProjection P hP ε hε x.val = 0 := by
  apply Subtype.ext
  rw [involutionProjection_val, Module.End.mem_eigenspace_iff.mp x.property,
    smul_smul, mul_neg, hε, neg_one_smul, add_neg_cancel, smul_zero]
  rfl

/-- Compression of an endomorphism to a chosen involution eigenspace. -/
def involutionCompression : Module.End ℂ X →ₗ[ℂ] Module.End ℂ (P.eigenspace ε) where
  toFun T := (involutionProjection P hP ε hε).comp (T.comp (P.eigenspace ε).subtype)
  map_add' S T := LinearMap.ext fun x ↦
    map_add (involutionProjection P hP ε hε) (S x.val) (T x.val)
  map_smul' c T := LinearMap.ext fun x ↦
    map_smul (involutionProjection P hP ε hε) c (T x.val)

theorem involutionCompression_extension (T : volumeHomSubmodule P ε ε) :
    involutionCompression P hP ε hε T.val = volumeEndHomEquiv P hP ε ε hε T :=
  LinearMap.ext fun x ↦ involutionProjection_coe P hP ε hε
    (volumeEndHomEquiv P hP ε ε hε T x)

theorem involutionCompression_involution :
    involutionCompression P hP ε hε P = ε • (1 : Module.End ℂ (P.eigenspace ε)) := by
  apply LinearMap.ext
  intro x
  change involutionProjection P hP ε hε (P x.val) = ε • x
  rw [involutionProjection_involution, involutionProjection_coe]

theorem involutionCompression_surjective :
    Function.Surjective (involutionCompression P hP ε hε) := by
  intro S
  let T := (volumeEndHomEquiv P hP ε ε hε).symm S
  exact ⟨T.val, (involutionCompression_extension P hP ε hε T).trans
    ((volumeEndHomEquiv P hP ε ε hε).apply_symm_apply S)⟩

theorem involutionCompression_eq_zero_of_anticommute (T : Module.End ℂ X)
    (hT : P * T = -(T * P)) : involutionCompression P hP ε hε T = 0 := by
  apply LinearMap.ext
  intro x
  have hx : T x.val ∈ P.eigenspace (-ε) := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := LinearMap.congr_fun hT x.val
    change P (T x.val) = -(T (P x.val)) at h
    simpa only [Module.End.mem_eigenspace_iff.mp x.property, map_smul, neg_smul] using h
  exact involutionProjection_opposite P hP ε hε ⟨T x.val, hx⟩

include hP hε in
/-- An invertible anticommuting operator makes both involution eigenspaces nonzero. -/
theorem nontrivial_eigenspace_of_anticommute [Nontrivial X]
    (T : Module.End ℂ X) (hT : Function.Bijective T) (hPT : P * T = -(T * P)) :
    Nontrivial (P.eigenspace ε) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  by_cases hp : involutionProjection P hP ε hε x = 0
  · let y := involutionProjection P hP (-ε) (by simpa using hε) x
    have hy : y ≠ 0 := by
      intro hy
      apply hx
      have h := involutionProjection_add_opposite P hP ε hε x
      change (involutionProjection P hP ε hε x).val + y.val = x at h
      simpa only [hp, hy, Submodule.coe_zero, add_zero] using h.symm
    let z : P.eigenspace ε := ⟨T y.val, by
      apply Module.End.mem_eigenspace_iff.mpr
      have h := LinearMap.congr_fun hPT y.val
      change P (T y.val) = -(T (P y.val)) at h
      simpa only [Module.End.mem_eigenspace_iff.mp y.property, map_smul, map_neg, neg_smul, neg_neg] using h⟩
    apply nontrivial_of_ne z 0
    intro hz
    apply hy
    apply Subtype.ext
    apply hT.injective
    exact (congrArg Subtype.val hz).trans T.map_zero.symm
  · exact nontrivial_of_ne (involutionProjection P hP ε hε x) 0 hp

end ClassicalFPP
