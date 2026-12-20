import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactCharacters
import Mathlib.RepresentationTheory.Irreducible

/-! Multiplicity bounds for the compact constituents of the plane module. -/

noncomputable section

open Matrix Representation
open scoped Matrix TensorProduct Matrix.Norms.Operator Manifold ContDiff

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- A nonzero intertwiner from an irreducible compact representation onto
one positive-degree extreme constituent is an equivalence. -/
theorem planeDiscreteExtremeCompactType_equiv_of_nonzero_intertwiner
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ planeOriginalPlaneCompact U)
    [Representation.IsIrreducible τ]
    (j : ℕ) (hj : 0 < j)
    (f : τ.IntertwiningMap (planeDiscreteExtremeCompactType j))
    (hf : f ≠ 0) :
    Nonempty (τ.Equiv (planeDiscreteExtremeCompactType j)) := by
  have hker := (eq_bot_or_eq_top f.ker)
  have hinj : Function.Injective f := by
    rcases hker with hbot | htop
    · intro x y hxy
      have hmem : x - y ∈ f.ker := by
        change f (x - y) = 0
        rw [map_sub, hxy, sub_self]
      rw [hbot] at hmem
      exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hmem)
    · exfalso
      apply hf
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      have hv : v ∈ f.ker := by rw [htop]; exact Submodule.mem_top
      exact hv
  have hrange_ne : f.range ≠ ⊥ := by
    intro hbot
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : f v ∈ f.range := ⟨v, rfl⟩
    rw [hbot] at hv
    exact (Submodule.mem_bot ℂ).mp hv
  have hrange : f.range = ⊤ :=
    ((planeDiscreteExtremeCompactType_irreducible j hj).2 f.range).resolve_left
      hrange_ne
  have hsurj : Function.Surjective f := by
    intro w
    have hw : w ∈ (⊤ : Subrepresentation (planeDiscreteExtremeCompactType j)) :=
      Submodule.mem_top
    rw [← hrange] at hw
    exact hw
  exact ⟨f.ofBijective ⟨hinj, hsurj⟩⟩

/-- An irreducible compact representation has nonzero intertwining maps into
at most one constituent of the two-string orthogonal sum. -/
theorem planeDiscreteCompactSum_at_most_one_constituent
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ planeOriginalPlaneCompact U)
    [Representation.IsIrreducible τ]
    (k : ℕ) (hk : 0 < k) (n m : ℕ) (hnm : n ≠ m)
    (f : τ.IntertwiningMap (planeDiscreteExtremeCompactType (k + 2 * n)))
    (g : τ.IntertwiningMap (planeDiscreteExtremeCompactType (k + 2 * m))) :
    f = 0 ∨ g = 0 := by
  by_contra h
  push_neg at h
  let eₙ := Classical.choice
    (planeDiscreteExtremeCompactType_equiv_of_nonzero_intertwiner τ
      (k + 2 * n) (by omega) f h.1)
  let eₘ := Classical.choice
    (planeDiscreteExtremeCompactType_equiv_of_nonzero_intertwiner τ
      (k + 2 * m) (by omega) g h.2)
  have hdeg : k + 2 * n ≠ k + 2 * m := by omega
  exact planeDiscreteExtremeCompactType_inequivalent
    (k + 2 * n) (k + 2 * m) (by omega) (by omega) hdeg
    ⟨eₙ.symm.trans eₘ⟩

end ClassicalFPP.SectionFour.RealPlane
