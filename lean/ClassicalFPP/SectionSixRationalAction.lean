import ClassicalFPP.SectionSixRegularDifferential
import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.ProductRationalHighestWeights

/-! Compact conjugation of a weight vector before projection onto its irreducible constituent. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}

/-- The rational representation inducing the given compact action. -/
structure RationalAction (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (ρ : Representation ℂ K V) where
  action : RationalRepresentation A V
  atPoint : ∀ k, ρ k = pointRepresentation action (κ k)

def rotate (k : K) : K →* K where
  toFun l := k⁻¹ * l * k
  map_one' := by simp
  map_mul' l m := by simp [mul_assoc]

def compactEquiv (ρ : Representation ℂ K V) (k : K) : V ≃ₗ[ℂ] V where
  toLinearMap := ρ k
  invFun := ρ k⁻¹
  left_inv x := Representation.inv_self_apply ρ k x
  right_inv x := Representation.self_inv_apply ρ k x

variable {ρ : Representation ℂ K V} (G : RationalAction κ ρ) (k : K)

def RationalAction.conjugate (P : CartanPair A g) (k : K) : P.k →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (compactEquiv ρ k).symm.lieConj.toLieHom.comp (compactRationalLieAction P G.action)

/-- The derivative of the conjugated action on the compact real points
is the conjugate of the rational differential. -/
theorem RationalAction.differential (Y : P.k) (x : V) :
    HasRegularDifferential κ ((compactTangentEquiv P).symm Y)
      (fun l ↦ (ρ.comp (rotate k)) l x) (G.conjugate P k Y x) := by
  have he : (fun l ↦ (ρ.comp (rotate k)) l x) =
      (fun l ↦ ρ k⁻¹ (pointRepresentation G.action (κ l) (ρ k x))) := by
    funext l
    change ρ (k⁻¹ * l * k) x = _
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← G.atPoint l]
  rw [he]
  exact (HasRegularDifferential.orbit κ _ G.action (ρ k x)).map (ρ k⁻¹)

/-- The projection need only intertwine the compact real points. Their
Zariski density then determines the full Lie action on its image. -/
theorem projected_differential
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    {τ : CompactType A} (F : ρ.IntertwiningMap (typeAt κ τ))
    {v : V} (Y : P.k) {a : ℂ}
    (h : HasRegularDifferential κ ((compactTangentEquiv P).symm Y)
      (fun l ↦ (ρ.comp (rotate k)) l v) (a • v)) :
    compactRationalLieAction P τ.action Y (typeAt κ τ k (F v)) = a • typeAt κ τ k (F v) := by
  have ht := h.map ((typeAt κ τ k).comp F.toLinearMap)
  have he : (fun l ↦ typeAt κ τ k (F ((ρ.comp (rotate k)) l v))) =
      (fun l ↦ typeAt κ τ l (typeAt κ τ k (F v))) := by
    funext l
    change typeAt κ τ k (F (ρ (k⁻¹ * l * k) v)) = _
    rw [F.isIntertwining, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply,
      ← map_mul, ← mul_assoc k, ← mul_assoc k, mul_inv_cancel, one_mul]
  simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, map_smul] at ht
  rw [he] at ht
  exact (HasRegularDifferential.orbit κ _ τ.action _).unique ht hs

end ClassicalFPP.SectionSix
