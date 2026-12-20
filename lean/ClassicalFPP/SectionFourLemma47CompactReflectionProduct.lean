import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv
import ClassicalFPP.SectionFourLemma47ProductCharacter

/-! The common subgroup of rotations, line signs, and the residual compact group. -/

noncomputable section

open WithConv SemidirectProduct
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

/-- The sign and residual factors, on which all plane reflections act trivially. -/
abbrev Lemma47CompactSpectators (j b m : ℕ) :=
  (((Fin j ⊕ Fin b) → rootsOfUnity 2 ℂ) × WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ))

/-- The product of plane rotations, the line signs, and the residual factor. -/
abbrev Lemma47CompactRotationProduct (R j b m : ℕ) :=
  (Fin R → planeComplexRotations) × Lemma47CompactSpectators j b m

/-- The finite product of the plane reflection subgroups. -/
abbrev Lemma47CompactReflectionProduct (R : ℕ) := Fin R → planeComplexReflections

/-- The conjugation action of the plane reflections, acting independently on each plane. -/
def lemma47CompactReflectionAction (R j b m : ℕ) :
    Lemma47CompactReflectionProduct R →* MulAut (Lemma47CompactRotationProduct R j b m) :=
  productReflectionAction (H := Lemma47CompactSpectators j b m) (fun _ : Fin R ↦ planeComplexReflectionAction)

/-- The product of the plane semidirect decompositions, with the common
spectator factors carried along. -/
def lemma47CompactFactorSemidirectEquiv (R j b m : ℕ) :
    Lemma47CompactRotationProduct R j b m ⋊[lemma47CompactReflectionAction R j b m]
      Lemma47CompactReflectionProduct R ≃* Lemma47CompactFactorPoints R j b m where
  toFun x := (fun i ↦ planeComplexSemidirectEquiv ⟨x.left.1 i, x.right i⟩, x.left.2)
  invFun x := ⟨(fun i ↦ (planeComplexSemidirectEquiv.symm (x.1 i)).left, x.2),
    fun i ↦ (planeComplexSemidirectEquiv.symm (x.1 i)).right⟩
  left_inv x := by
    apply SemidirectProduct.ext
    · apply Prod.ext
      · funext i
        exact congrArg SemidirectProduct.left (planeComplexSemidirectEquiv.symm_apply_apply ⟨x.left.1 i, x.right i⟩)
      · rfl
    · funext i
      exact congrArg SemidirectProduct.right (planeComplexSemidirectEquiv.symm_apply_apply ⟨x.left.1 i, x.right i⟩)
  right_inv x := by
    apply Prod.ext
    · funext i
      exact planeComplexSemidirectEquiv.apply_symm_apply (x.1 i)
    · rfl
  map_mul' x y := by
    apply Prod.ext
    · funext i
      let u : planeComplexRotations ⋊[planeComplexReflectionAction] planeComplexReflections := ⟨x.left.1 i, x.right i⟩
      let v : planeComplexRotations ⋊[planeComplexReflectionAction] planeComplexReflections := ⟨y.left.1 i, y.right i⟩
      change planeComplexSemidirectEquiv (u * v) = planeComplexSemidirectEquiv u * planeComplexSemidirectEquiv v
      exact map_mul _ _ _
    · rfl

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b

/-- The complete rotation and reflection factorization of the original
compact inducing group. -/
def lemma47SplitCompactReflectionEquiv
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d) :
    Lemma47CompactRotationProduct R j b m ⋊[lemma47CompactReflectionAction R j b m]
      Lemma47CompactReflectionProduct R ≃*
      WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ] ℂ) :=
  (lemma47CompactFactorSemidirectEquiv R j b m).trans
    (lemma47SplitCompactPointProductEquiv (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he).symm

end ClassicalFPP.SectionFour
