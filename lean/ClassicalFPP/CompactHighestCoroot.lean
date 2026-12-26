import ClassicalFPP.CompactParabolicHighestWeight
import Mathlib.Algebra.Lie.Sl2

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)
  {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local notation "K" => P.k
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement

set_option maxHeartbeats 1000000 in
private theorem coroot_nat_of_highest_on_subalgebra
    (L : LieSubalgebra ℂ K) (c : D.h →ₗ⁅ℂ⁆ L)
    (hc : ∀ H : D.h, (c H : K) = (H : K))
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (μ : C.Weight) {v : V} (hv : v ≠ 0)
    (hμ : ∀ H : D.h, d (c H) v = μ H • v)
    (hvpos : ∀ x : L, (x : K) ∈ N₊ → d x v = 0)
    (α : D.h.root) (hα : 0 < (α.1 D.positiveElement).re)
    (he : ∀ x ∈ rootSpace D.h (α.1 : D.h → ℂ), x ∈ L)
    (hf : ∀ x ∈ rootSpace D.h (fun H ↦ -α.1 H), x ∈ L) :
    ∃ n : ℕ, μ (D.coroot α) = (n : ℂ) := by
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket α
  let E : L := ⟨x.val, he x.val x.property⟩
  let F : L := ⟨y.val, hf y.val y.property⟩
  let H := c (D.coroot α)
  have hc0 : (D.coroot α : K) ≠ 0 := by
    intro h
    have h0 : D.coroot α = 0 := Subtype.ext h
    have h2 := D.coroot_normalized α
    rw [h0] at h2
    change (α.1 : Module.Dual ℂ D.h) 0 = 2 at h2
    simp at h2
  have hn : (α.1 : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  have ht : IsSl2Triple H E F := by
    refine ⟨fun h ↦ hc0 ((hc (D.coroot α)).symm.trans (congrArg Subtype.val h)),
      Subtype.ext (hxy.trans (hc (D.coroot α)).symm), ?_, ?_⟩
    · apply Subtype.ext
      change ⁅(H : K), (x : K)⁆ = 2 • (x : K)
      rw [hc, C.compactRootSpace_lie_eq_smul α.1.toLinear x.property, hn]
      simp [two_smul]
    · apply Subtype.ext
      change ⁅(H : K), (y : K)⁆ = -(2 • (y : K))
      rw [hc, C.compactRootSpace_lie_eq_smul (-α.1.toLinear) y.property]
      simp only [LinearMap.neg_apply, hn, neg_smul, two_smul, one_smul]
  letI := LieRingModule.compLieHom V d
  letI := LieModule.compLieHom V d
  have hx : (x : K) ∈ N₊ :=
    LieSubmodule.mem_iSup_of_mem α.1.toLinear (LieSubmodule.mem_iSup_of_mem hα x.property)
  have hp : ht.HasPrimitiveVectorWith v (μ (D.coroot α)) := ⟨hv, hμ _, hvpos E hx⟩
  exact hp.exists_nat

/-- A highest vector in a finite-dimensional compact representation has
nonnegative real evaluation on every positive compact coroot. -/
theorem compactHighest_coroot_nonneg
    (d : K →ₗ⁅ℂ⁆ Module.End ℂ V) (μ : C.Weight) {v : V} (hv : v ≠ 0)
    (hμ : ∀ H : D.h, d (H : K) v = μ H • v)
    (hvpos : ∀ x : N₊, d (x : K) v = 0)
    (α : D.h.root) (hα : 0 < (α.1 D.positiveElement).re) :
    0 ≤ (μ (D.coroot α)).re := by
  let L : LieSubalgebra ℂ K := ⊤
  let c := LieSubalgebra.inclusion (show D.h ≤ L from le_top)
  obtain ⟨n, hn⟩ := C.coroot_nat_of_highest_on_subalgebra L c (fun _ ↦ rfl)
    (d.comp L.incl) μ hv hμ (fun x hx ↦ hvpos ⟨x, hx⟩) α hα
    (fun _ _ ↦ LieSubalgebra.mem_top _) (fun _ _ ↦ LieSubalgebra.mem_top _)
  rw [hn, Complex.natCast_re]
  exact Nat.cast_nonneg _

/-- A highest vector in a finite-dimensional compact Levi representation
has nonnegative real evaluation on the positive compact coroots of the Levi. -/
theorem compactLeviHighest_coroot_nonneg
    (d : (Q.l.comap P.k.incl) →ₗ⁅ℂ⁆ Module.End ℂ V) (μ : C.Weight) {v : V} (hv : v ≠ 0)
    (hμ : ∀ H : D.h, d (C.compactCartanIntoLevi H) v = μ H • v)
    (hvpos : ∀ x : Q.l.comap P.k.incl, (x : K) ∈ N₊ → d x v = 0)
    (α : D.h.root) (hα : 0 < (α.1 D.positiveElement).re)
    (hg : α.1 C.compactGrading = 0) :
    0 ≤ (μ (D.coroot α)).re := by
  have hm (a : Module.Dual ℂ D.h) (ha : a C.compactGrading = 0) (x : K)
      (hx : x ∈ rootSpace D.h (a : D.h → ℂ)) : x ∈ Q.l.comap P.k.incl := by
    change (x : 𝔤) ∈ Q.l
    apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
    have hh := C.compactRootSpace_lie_eq_smul a hx C.compactGrading
    rw [ha, zero_smul] at hh
    rw [← C.grading_eq, C.include_eq]
    exact congrArg P.k.incl hh
  obtain ⟨n, hn⟩ := C.coroot_nat_of_highest_on_subalgebra (Q.l.comap P.k.incl)
    C.compactCartanIntoLevi (fun _ ↦ rfl) d μ hv hμ hvpos α hα
    (hm α.1.toLinear hg) (hm (-α.1.toLinear) (by simp [hg]))
  rw [hn, Complex.natCast_re]
  exact Nat.cast_nonneg _

end ClassicalFPP.BottomLayerCartan
