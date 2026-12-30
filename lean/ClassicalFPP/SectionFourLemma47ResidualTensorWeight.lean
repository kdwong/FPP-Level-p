import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma47ProductPointAction
import ClassicalFPP.SectionFourLemma47DiagonalConjugation
import ClassicalFPP.SectionFourLemma47ComplexPlanePoints
import ClassicalFPP.SectionFourLemma47Holomorphic

/-! Detection of a residual diagonal weight in the enlarged inducing coefficient. -/

noncomputable section
open Langlands.HarishChandra

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "M" => (originalSymplecticCartanPair m).pairCoordinates
local notation "Levi" => lemma47SplitLeviPair w
local notation "plane" => (lemma47SplitInducingPlane (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "line" => (lemma47SplitInducingLine (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

/-- The compact probe in which only the residual diagonal point varies. -/
def lemma47ResidualDiagonalProbe
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (z : Fin m → ℂˣ) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ] ℂ :=
  lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
    (lemma47NativeDiagonalPoint m z) (fun _ ↦ planeOrthogonalDiagonalPoint 1) (fun _ ↦ 1)
    (fun _ ↦ one_pow 2)

local notation "rprobe" => (lemma47ResidualDiagonalProbe (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
private theorem residual_probe_plane (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (z : Fin m → ℂˣ) (i : Fin R) : atPoint (rprobe z) (plane k hk i).coaction = LinearMap.id := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.id_apply]
  have h := lemma47InducingPlane_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (lemma47NativeDiagonalPoint m z) (fun _ ↦ planeOrthogonalDiagonalPoint 1) (fun _ ↦ 1)
    (fun _ ↦ one_pow 2) k hk i v
  exact h.trans (by rw [planeOrthogonalDiagonalPoint_one, atPoint_convOne])

include e d hd he in
private theorem residual_probe_line (A : ℕ) (z : Fin m → ℂˣ) (i : Fin j ⊕ Fin b) :
    atPoint (rprobe z) (line A i).coaction = LinearMap.id := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.id_apply]
  have h := lemma47InducingLine_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (lemma47NativeDiagonalPoint m z) (fun _ ↦ planeOrthogonalDiagonalPoint 1) (fun _ ↦ 1)
    (fun _ ↦ one_pow 2) A i v
  exact h.trans (by rw [one_pow, one_smul])

include e d hd he in
/-- Every residual diagonal character on a nonzero vector of the
enlarged inducing coefficient occurs on the residual module itself. -/
theorem lemma47SplitInducingCoefficient_residual_weight (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations M) (μ : Fin m → ℤ) (v : (indcoef A k hk H).V) (hv : v ≠ 0)
    (h : ∀ z : Fin m → ℂˣ, atPoint (rprobe z) (indcoef A k hk H).coaction v =
      (∏ i, (((z i) ^ μ i : ℂˣ) : ℂ)) • v) :
    ∃ y : H.V, y ≠ 0 ∧ ∀ i, originalCompactMatrixAction m H.coaction (Matrix.single i i (1 : ℂ)) y =
      (μ i : ℂ) • y := by
  let character : (Fin m → ℂˣ) → ℂ := fun z ↦ ∏ i, (((z i) ^ μ i : ℂˣ) : ℂ)
  let eval : (Fin m → ℂˣ) → B →ₐ[ℂ] ℂ := fun z ↦ rprobe z
  let L := lemma47SplitResidualModule I₀ e d hd he (Equiv.refl (Fin m)) H
  let xs := List.ofFn (plane k hk)
  let ys := List.ofFn (fun i : Fin j ↦ line A (.inl i))
  let zs := List.ofFn (fun i : Fin b ↦ line A (.inr i))
  let Q := zs.foldr Representations.rationalTensorProduct L
  let T := ys.foldr Representations.rationalTensorProduct Q
  have hxs : ∀ z, ∀ X ∈ xs, atPoint (rprobe z) X.coaction = LinearMap.id := by
    intro z X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    exact residual_probe_plane e d hd he k hk z i
  have hys : ∀ z, ∀ X ∈ ys, atPoint (rprobe z) X.coaction = LinearMap.id := by
    intro z X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    exact residual_probe_line e d hd he A z (.inl i)
  have hzs : ∀ z, ∀ X ∈ zs, atPoint (rprobe z) X.coaction = LinearMap.id := by
    intro z X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    exact residual_probe_line e d hd he A z (.inr i)
  obtain ⟨t, ht, hte⟩ := pairTensorFold_eigenvector_tail (P := Levi) eval character xs T hxs v hv h
  obtain ⟨u, hu, hue⟩ := pairTensorFold_eigenvector_tail (P := Levi) eval character ys Q hys t ht hte
  obtain ⟨y, hy, hye⟩ := pairTensorFold_eigenvector_tail (P := Levi) eval character zs L hzs u hu hue
  refine ⟨y, hy, lemma47OriginalDiagonalWeight_of_atPoint m H.coaction μ y ?_⟩
  intro z
  have he' := lemma47InducingResidual_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (lemma47NativeDiagonalPoint m z) (fun _ ↦ planeOrthogonalDiagonalPoint 1) (fun _ ↦ 1)
    (fun _ ↦ one_pow 2) H y
  exact he'.symm.trans (hye z)

include e d hd he in
/-- A residual diagonal eigenvalue in the inducing coefficient satisfies
the holomorphic lower bounds and the even trace condition. -/
theorem lemma47SplitInducingCoefficient_holomorphic_weight (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (u : Y.obj.V) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u = ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0)
    (μ : Fin m → ℤ) (v : (indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)).V) (hv : v ≠ 0)
    (h : ∀ z : Fin m → ℂˣ, atPoint (rprobe z) (indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)).coaction v =
      (∏ i, (((z i) ^ μ i : ℂˣ) : ℂ)) • v) :
    (∀ i, (A : ℤ) ≤ μ i) ∧ ∃ d : ℕ, (∑ i, (μ i - (A : ℤ))) = 2 * (d : ℤ) := by
  obtain ⟨y, hy, hdiag⟩ := lemma47SplitInducingCoefficient_residual_weight e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y) μ v hv h
  refine original_holomorphic_weight_lower_and_even_trace m Y hY (A : ℤ) u hu ?_ hlower μ y hy ?_
  · simpa only [Int.cast_natCast] using hscalar
  · intro f
    rw [← Matrix.sum_single_eq_diagonal, map_sum, LinearMap.sum_apply]
    have hterm (i : Fin m) : originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction
        (Matrix.single i i (f i : ℂ)) y = ((μ i * f i : ℤ) : ℂ) • y := by
      rw [show Matrix.single i i (f i : ℂ) = (f i : ℂ) • Matrix.single i i (1 : ℂ) by simp,
        map_smul, LinearMap.smul_apply, show originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction
            (Matrix.single i i (1 : ℂ)) y = (μ i : ℂ) • y from hdiag i,
        smul_smul, Int.cast_mul, mul_comm]
    simp only [hterm, Int.cast_sum, Finset.sum_smul]

end ClassicalFPP.SectionFour
