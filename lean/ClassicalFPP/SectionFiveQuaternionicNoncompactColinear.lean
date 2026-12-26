import ClassicalFPP.SectionFiveQuaternionicNoncompactRationalEquiv

/-! Rational equivariance of the original noncompact tensor equivalence. -/

noncomputable section
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The tensor equivalence intertwines the rational coactions of the
original compact product. -/
theorem originalQuaternionicNoncompactTensorEquiv_colinear :
    let P := originalQuaternionicSymplecticCartanPair p q
    let hC := quaternionicCompactProductAlgebraicPointsSeparate p q
    let c := productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
    let d := P.noncompactAdjointComodule hC
    let F := originalQuaternionicNoncompactTensorEquiv p q
    F.toLinearMap.rTensor (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) ∘ₗ c.coact =
      d.coact ∘ₗ F.toLinearMap := by
  intro P hC c d F
  have hpoint : ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] ℂ) t,
      F (atPoint k c t) = atPoint k d (F t) := by
    intro k t
    exact originalQuaternionicNoncompactTensorEquiv_atPoint p q (WithConv.toConv k) t
  letI := c
  letI := d
  apply LinearMap.ext
  intro t
  change (F.toLinearMap.rTensor (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q))
    (c.coact t) = d.coact (F t)
  apply tensor_eq_of_algebraicPoints
    (B := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
    (V := P.p) hC
  intro k
  change LinearMap.tensorComponent k.toLinearMap
      (TensorProduct.map F.toLinearMap LinearMap.id (c.coact t)) =
    LinearMap.tensorComponent k.toLinearMap (d.coact (F t))
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact hpoint k t

end ClassicalFPP.SectionFive
