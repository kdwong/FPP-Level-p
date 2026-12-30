import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCentralRadicalFiberCoordinates

/-! The prescribed positive plane vectors span the actual relative
compact-Cartan nilradical. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual two-dimensional split-axis fibers. -/
abbrev centralPairedFiberIndices (n s : ℕ) := {q : Fin (n - s) // q.val < s}

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "I" => centralPairedFiberIndices n s
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "F[" v "]" => centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform v

def centralOriginalRadicalCoefficients : (N).radical.V →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi fun q ↦
    ((LinearMap.proj 1).comp ((LinearMap.proj 0).comp planeIsotropicLieMatrix)).comp
      ((centralOrdinaryDerivedPlaneProjection s hs q.val q.property).toLinearMap.comp
        (centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform))

theorem centralOriginalRadicalCoefficients_apply (v : (N).radical.V) (q : I) :
    centralOriginalRadicalCoefficients s hs hpos mu hmu hlen hform v q =
      planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q.val q.property
        (F[v])) 0 1 := rfl

theorem centralOrdinaryPositivePlaneFiber_projection
    (q r : Fin (n - s)) (hq : q.val < s) (hr : r.val < s) :
    centralOrdinaryDerivedPlaneProjection s hs q hq
      (centralOrdinaryPositivePlaneFiber s hs r hr) = if q = r then planeE else 0 := by
  by_cases h : q = r
  · subst r
    rw [if_pos rfl]
    have hp : centralOrdinaryPlaneLieProjection s hs q hq
        (centralOrdinaryPositivePlaneFiber s hs q hr) = planeE.val := by
      change (Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm)
        ((Pi.single q ((Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hr).symm).symm
          planeE.val) : L) q) = planeE.val
      rw [Pi.single_eq_same, LieEquiv.apply_symm_apply]
    have ht : planeTracelessProjection planeE.val = planeE := by
      apply Subtype.ext
      ext i k
      fin_cases i <;> fin_cases k <;> norm_num [planeTracelessProjection, planeE]
    exact (congrArg planeTracelessProjection hp).trans ht
  · rw [if_neg h]
    have hp : centralOrdinaryPlaneLieProjection s hs q hq
        (centralOrdinaryPositivePlaneFiber s hs r hr) = 0 := by
      change (Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm)
        ((centralOrdinaryPositivePlaneFiber s hs r hr) q) = 0
      simp only [centralOrdinaryPositivePlaneFiber, Pi.single_eq_of_ne h, map_zero]
    exact (congrArg planeTracelessProjection hp).trans (map_zero planeTracelessProjection)

theorem centralOriginalRadicalFiberCoordinates_sum (v : (N).radical.V) :
    (F[v]) = ∑ q : I, centralOriginalRadicalCoefficients s hs hpos mu hmu hlen hform v q •
      centralOrdinaryPositivePlaneFiber s hs q.val q.property := by
  let c := centralOriginalRadicalCoefficients s hs hpos mu hmu hlen hform v
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hq : q.val < s
  · let i : I := ⟨q, hq⟩
    have hf : (F[v]) q = c i • centralOrdinaryPositivePlaneFiber s hs q hq q := by
      let e : Matrix {i : Fin n // centralSplitAxis s hs i = q}
          {i : Fin n // centralSplitAxis s hs i = q} ℂ ≃ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm
      apply e.injective
      have hp : e (centralOrdinaryPositivePlaneFiber s hs q hq q) = planeE.val := by
        change e ((Pi.single q (e.symm planeE.val) : L) q) = planeE.val
        rw [Pi.single_eq_same, e.apply_symm_apply]
      have hline := centralOriginalRadicalFiberCoordinates_positive_line
        s hs hpos mu hmu hlen hform v q hq
      have hh := hline.trans (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ c i • M) hp).symm
      exact hh.trans (map_smul e (c i) (centralOrdinaryPositivePlaneFiber s hs q hq q)).symm
    rw [Finset.sum_eq_single i]
    · exact hf
    · intro r _ hri
      have hqr : q ≠ r.val := by
        intro he
        exact hri (Subtype.ext he.symm)
      simp only [centralOrdinaryPositivePlaneFiber, Pi.single_eq_of_ne hqr, smul_zero]
    · simp
  · rw [centralOriginalRadicalFiberCoordinates_line_zero s hs hpos mu hmu hlen hform v q (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hqr : q ≠ r.val := by
      intro he
      subst q
      exact hq r.property
    simp only [centralOrdinaryPositivePlaneFiber, Pi.single_eq_of_ne hqr, smul_zero]

private theorem sum_of_compatible_embeddings {V W Y ι : Type} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Y] [Module ℂ Y]
    (F : V →ₗ[ℂ] Y) (G : W →ₗ[ℂ] Y) (hf : Function.Injective F)
    (x : V) (v : ι → V) (w : ι → W) (c : ι → ℂ) (z : W)
    (hz : z = ∑ i, c i • w i) (hx : G z = F x) (hv : ∀ i, F (v i) = G (w i)) :
    x = ∑ i, c i • v i := by
  apply hf
  rw [← hx,hz,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,map_smul,hv]

/-- Every vector of the actual nilradical is the specified linear
combination of its genuine positive plane vectors. -/
theorem centralOriginalPlaneRadicalVector_spans (v : (N).radical.V) :
    v = ∑ q : I, centralOriginalRadicalCoefficients s hs hpos mu hmu hlen hform v q •
      centralOriginalPlaneRadicalVector s hs hpos mu hmu hlen hform q.val q.property := by
  exact sum_of_compatible_embeddings (N).radicalEmbedding (E).toLinearMap
    (N).radical_injective v
    (fun q : I ↦ centralOriginalPlaneRadicalVector s hs hpos mu hmu hlen hform q.val q.property)
    (fun q : I ↦ centralOrdinaryPositivePlaneFiber s hs q.val q.property)
    (centralOriginalRadicalCoefficients s hs hpos mu hmu hlen hform v) (F[v])
    (centralOriginalRadicalFiberCoordinates_sum s hs hpos mu hmu hlen hform v)
    (centralOriginalRadicalFiberCoordinates_embedding s hs hpos mu hmu hlen hform v)
    (fun q : I ↦ centralOriginalPlaneRadicalVector_embedding s hs hpos mu hmu hlen hform q.val q.property)

end ClassicalFPP.SectionFour
