import AlgebraicFPP.Symplectic.PlaneProduct
import ClassicalFPP.SectionFourLemma47PlaneInducingWeight
import ClassicalFPP.SectionFourLemma47ComplexPlanePoints

/-! Admissibility of the inducing coefficient with a residual symplectic factor. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane CompactMultiplicity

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

local notation "S" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
local notation "res" => (lemma47SplitResidualModule (n := n) (m := m) (Z := Fin m) (J := J₀)
  I₀ e d hd he (Equiv.refl (Fin m)))

include e d hd he in
/-- Finite compact multiplicities for the actual enlarged coefficient.
The residual module can be any Harish–Chandra module. -/
theorem splitInducingCoefficient_admissible
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations.{0} M) (hH : H.IsHarishChandra) :
    Admissible (fun p ↦ atPoint p (indcoef A k hk H).coaction) := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  let q (x : S →ₐ[ℂ] ℂ) := probe x (fun _ ↦ planeOrthogonalDiagonalPoint 1)
    (fun _ ↦ 1) (fun _ ↦ one_pow 2)
  let p (i : Fin R) := lemma47PlaneDiagonalProbe e d hd he i z
  have hres : Admissible (fun x ↦ atPoint (q x) (res H).coaction) := by
    refine (of_harishChandra hH).of_inclusion _ LinearMap.id Function.injective_id ?_
    exact fun x ↦ ⟨x, fun v ↦ lemma47InducingResidual_atProductPoint
      e d hd he x (fun _ ↦ planeOrthogonalDiagonalPoint 1)
      (fun _ ↦ 1) (fun _ ↦ one_pow 2) H v⟩
  have hplane (x : S →ₐ[ℂ] ℂ) (i : Fin R) :
      atPoint (q x) (plane k hk i).coaction = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have h := lemma47InducingPlane_atProductPoint e d hd he x
      (fun _ ↦ planeOrthogonalDiagonalPoint 1) (fun _ ↦ 1) (fun _ ↦ one_pow 2) k hk i v
    exact h.trans (by rw [planeOrthogonalDiagonalPoint_one, atPoint_convOne] <;> rfl)
  have hline (x : S →ₐ[ℂ] ℂ) (l : Fin j ⊕ Fin b) :
      atPoint (q x) (line A l).coaction = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have h := lemma47InducingLine_atProductPoint e d hd he x
      (fun _ ↦ planeOrthogonalDiagonalPoint 1) (fun _ ↦ 1) (fun _ ↦ one_pow 2) A l v
    exact h.trans (by rw [one_pow, one_smul] <;> rfl)
  have hother (i l : Fin R) (hl : l ≠ i) :
      atPoint (p i) (plane k hk l).coaction = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact (lemma47PlaneProbe_factor e d hd he k hk i z l v).trans
      (by rw [if_neg hl, planeOrthogonalDiagonalPoint_one, atPoint_convOne] <;> rfl)
  let v (i : Fin R) : Module.Basis (Bool × ℕ) ℂ (plane k hk i).V := Finsupp.basisSingleOne
  refine admissible_plane_product (plane k hk) (line A) (res H) q p hres hplane hother
    (fun i ↦ lemma47PlaneProbe_residual e d hd he H i z)
    (fun _ ↦ LinearEquiv.refl ℂ ℂ) hline
    (fun i l ↦ lemma47PlaneProbe_line e d hd he A i z l) k hk v ?_
  intro i t
  obtain ⟨s, n₀⟩ := t
  refine (lemma47PlaneProbe_factor e d hd he k hk i z i (planeDiscreteBasis s n₀)).trans ?_
  change _ = planeValue (k i) (s, n₀) • planeDiscreteBasis s n₀
  rw [if_pos rfl, planeDiscreteRationalCompact_diagonal_basis]
  simp [planeValue, z]

end ClassicalFPP.SectionFour
