import ClassicalFPP.SectionFourLemma47ResidualTensorWeight
import ClassicalFPP.SectionFourLemma47PlaneTensorWeights

/-! Detection of an individual discrete-plane weight in the enlarged inducing coefficient. -/

noncomputable section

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
local notation "probe" => (lemma47SplitCompactProductPoint (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "plane" => (lemma47SplitInducingPlane (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "line" => (lemma47SplitInducingLine (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

/-- The compact probe in which only one plane torus coordinate varies. -/
def lemma47PlaneDiagonalProbe
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (i : Fin R) (z : ℂˣ) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ] ℂ :=
  lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
    (lemma47NativeDiagonalPoint m (fun _ ↦ 1))
    (fun l ↦ planeOrthogonalDiagonalPoint (if l = i then z else 1)) (fun _ ↦ 1) (fun _ ↦ one_pow 2)

local notation "pprobe" => (lemma47PlaneDiagonalProbe (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
theorem lemma47PlaneProbe_factor (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (i : Fin R) (z : ℂˣ) (l : Fin R) (v : planeDiscreteCarrier) :
    atPoint (pprobe i z) (plane k hk l).coaction v =
      atPoint (planeOrthogonalDiagonalPoint (if l = i then z else 1)) (planeDiscreteRationalCompact (k l) (hk l)) v :=
  lemma47InducingPlane_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (lemma47NativeDiagonalPoint m (fun _ ↦ 1))
    (fun l ↦ planeOrthogonalDiagonalPoint (if l = i then z else 1)) (fun _ ↦ 1) (fun _ ↦ one_pow 2) k hk l v

include e d hd he in
theorem lemma47PlaneProbe_line (A : ℕ) (i : Fin R) (z : ℂˣ) (l : Fin j ⊕ Fin b) :
    atPoint (pprobe i z) (line A l).coaction = LinearMap.id := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.id_apply]
  have h := lemma47InducingLine_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (lemma47NativeDiagonalPoint m (fun _ ↦ 1))
    (fun l ↦ planeOrthogonalDiagonalPoint (if l = i then z else 1)) (fun _ ↦ 1) (fun _ ↦ one_pow 2) A l v
  exact h.trans (by rw [one_pow, one_smul])

include e d hd he in
theorem lemma47PlaneProbe_residual (H : Representations M) (i : Fin R) (z : ℂˣ) :
    atPoint (pprobe i z)
      (lemma47SplitResidualModule I₀ e d hd he (Equiv.refl (Fin m)) H).coaction = LinearMap.id := by
  apply LinearMap.ext
  intro y
  have he' := lemma47InducingResidual_atProductPoint (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (lemma47NativeDiagonalPoint m (fun _ ↦ 1))
    (fun l ↦ planeOrthogonalDiagonalPoint (if l = i then z else 1)) (fun _ ↦ 1) (fun _ ↦ one_pow 2) H y
  exact he'.trans (by rw [lemma47NativeDiagonalPoint_one, atPoint_convOne]; rfl)

include e d hd he in
/-- A nonnegative character degree occurring in one plane of the
enlarged inducing coefficient is a discrete-series degree. -/
theorem lemma47SplitInducingCoefficient_plane_degree (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations M) (i : Fin R) (a : ℤ) (ha : 0 ≤ a) (v : (indcoef A k hk H).V) (hv : v ≠ 0)
    (h : ∀ z : ℂˣ, atPoint (pprobe i z) (indcoef A k hk H).coaction v = ((z ^ a).val : ℂ) • v) :
    ∃ r : ℕ, a = (k i : ℤ) + 2 * (r : ℤ) := by
  let L := lemma47SplitResidualModule I₀ e d hd he (Equiv.refl (Fin m)) H
  let ys := List.ofFn (fun i : Fin j ↦ line A (.inl i))
  let zs := List.ofFn (fun i : Fin b ↦ line A (.inr i))
  let Q := zs.foldr Representations.rationalTensorProduct L
  let T := ys.foldr Representations.rationalTensorProduct Q
  have hQ (z : ℂˣ) : atPoint (pprobe i z) Q.coaction = LinearMap.id := by
    refine pairTensorFold_atPoint_eq_id _ zs L ?_ (lemma47PlaneProbe_residual e d hd he H i z)
    intro X hX
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hX
    exact lemma47PlaneProbe_line e d hd he A i z (.inr l)
  have hT (z : ℂˣ) : atPoint (pprobe i z) T.coaction = LinearMap.id := by
    refine pairTensorFold_atPoint_eq_id _ ys Q ?_ (hQ z)
    intro X hX
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hX
    exact lemma47PlaneProbe_line e d hd he A i z (.inl l)
  have hx (z : ℂˣ) (l : Fin R) (hl : l ≠ i) : atPoint (pprobe i z) (plane k hk l).coaction = LinearMap.id := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.id_apply, lemma47PlaneProbe_factor e d hd he k hk i z l y, if_neg hl,
      planeOrthogonalDiagonalPoint_one, atPoint_convOne]
  let eval : ℂˣ → B →ₐ[ℂ] ℂ := fun z ↦ pprobe i z
  let character : ℂˣ → ℂ := fun z ↦ ((z ^ a).val : ℂ)
  obtain ⟨y, hy, hye⟩ := pairTensorFold_eigenvector_ofFn (P := Levi) eval character (plane k hk) T i hx hT v hv h
  let t : planeDiscreteCarrier ⊗[ℂ] ℂ := y ⊗ₜ[ℂ] 1
  have ht : t ≠ 0 := by
    intro hz
    apply hy
    have h' := congrArg (TensorProduct.rid ℂ planeDiscreteCarrier) hz
    simpa [t] using h'
  refine lemma47_discretePlane_tensor_weight (k i) (hk i) a ha t ht ?_
  intro z
  have h' := hye z
  change atPoint (pprobe i z) (plane k hk i).coaction y = ((z ^ a).val : ℂ) • y at h'
  rw [lemma47PlaneProbe_factor e d hd he k hk i z i y, if_pos rfl] at h'
  rw [TensorProduct.map_tmul, h', TensorProduct.smul_tmul']
  rfl

end ClassicalFPP.SectionFour
