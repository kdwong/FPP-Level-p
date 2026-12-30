import ClassicalFPP.SectionFourLemma47CompactProductPoint
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints
import ClassicalFPP.PairTensorFactorAction

/-! The individual actions at a point specified by the inducing factors. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "W" => Fin j ⊕ Fin b

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "S" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
local notation "M" => (originalSymplecticCartanPair m).pairCoordinates
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis I₀ e d)
local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "probe" => (lemma47SplitCompactProductPoint (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "plane" => (lemma47SplitInducingPlane (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "line" => (lemma47SplitInducingLine (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
/-- A probe acts on each inducing plane through that plane alone. -/
theorem lemma47InducingPlane_atProductPoint
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : Fin j ⊕ Fin b → ℂ) (hs : ∀ i, s i ^ 2 = 1)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (i : Fin R)
    (v : planeDiscreteCarrier) :
    atPoint (probe q p s hs) (plane k hk i).coaction v =
      atPoint (p i) (planeDiscreteRationalCompact (k i) (hk i)) v := by
  let x : B →ₐ[ℂ] ℂ := probe q p s hs
  let f : O →ₐ[ℂ] B := (lemma47SplitPlaneCoordinate (Z := Fin m) (J := J₀) I₀ e d hd he
    (.inl i) (Equiv.refl (Fin 2))).toAlgHom
  have hp : x.comp f = p i := lemma47SplitCompactProductPoint_plane
    (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q p s hs i
  calc
    _ = atPoint (x.comp f) (planeDiscreteRationalCompact (k i) (hk i)) v := by
      rw [← planeDiscreteRationalModule_coaction]
      exact lemma47SplitDiscretePlaneModule_atPoint (Z := Fin m) (J := J₀) I₀ e d hd he
        (.inl i) (Equiv.refl (Fin 2)) (k i) (hk i) x v
    _ = _ := congrArg (fun z : O →ₐ[ℂ] ℂ ↦ atPoint z (planeDiscreteRationalCompact (k i) (hk i)) v) hp

include e d hd he in
/-- A probe acts on each inducing line by the prescribed sign power. -/
theorem lemma47InducingLine_atProductPoint
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : Fin j ⊕ Fin b → ℂ) (hs : ∀ i, s i ^ 2 = 1)
    (A : ℕ) (i : W) (v : ℂ) :
    atPoint (probe q p s hs) (line A i).coaction v =
      (s i) ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i • v := by
  have h := lemma47SplitLineParity_atPoint (Z := Fin m) (J := J₀) I₀ e d hd he
    (.inr i) (Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i) (probe q p s hs) v
  have hp := lemma47SplitCompactProductPoint_line (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he q p s hs i
  refine Eq.trans h ?_
  exact congrArg (fun z : ℂ ↦ z ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i • v) hp

include e d hd he in
/-- The residual coefficient acts through the prescribed residual point. -/
theorem lemma47InducingResidual_atProductPoint
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : Fin j ⊕ Fin b → ℂ) (hs : ∀ i, s i ^ 2 = 1)
    (H : Representations M) (v : H.V) :
    atPoint (probe q p s hs)
      (lemma47SplitResidualModule I₀ e d hd he (Equiv.refl (Fin m)) H).coaction v = atPoint q H.coaction v := by
  let x : B →ₐ[ℂ] ℂ := probe q p s hs
  let f : S →ₐ[ℂ] B := (lemma47SplitResidualCoordinate (Z := Fin m) (J := J₀) I₀ e d hd he
    (Equiv.refl (Fin m))).toAlgHom
  have hq : x.comp f = q := lemma47SplitCompactProductPoint_residual
    (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q p s hs
  change atPoint x (lemma47SplitResidualModule (n := n) (m := m) (Z := Fin m) (J := J₀)
    I₀ e d hd he (Equiv.refl (Fin m)) H).coaction v = _
  have h := lemma47SplitResidualModule_atPoint (n := n) (m := m) (Z := Fin m) (J := J₀)
    I₀ e d hd he (Equiv.refl (Fin m)) H x v
  change _ = atPoint (x.comp f) H.coaction v at h
  rw [h, hq]

end ClassicalFPP.SectionFour
