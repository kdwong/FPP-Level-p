import ClassicalFPP.SectionFiveQuaternionicNoncompactOccurrence
import ClassicalFPP.RationalFirstLevel

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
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

private theorem occurrence_eq_subcomodule
    (δ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) :
    letI := (originalQuaternionicSymplecticCartanPair p q).adjoint
    ∀ (N M : TauCeti.Subcomodule ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε)),
    N = M →
    (letI := δ.action;
      letI := M.instComodule;
      θ.Occurs (TauCeti.Comodule.tensor ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
        (Fin δ.dim → ℂ) M)) →
    letI := δ.action
    letI := N.instComodule
    θ.Occurs (TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      (Fin δ.dim → ℂ) N) := by
  intro N M hNM hocc
  cases hNM
  exact hocc

/-- Occurrence in the product of a compact type with the two defining
representations gives a neighbour in the original quaternionic Cartan pair. -/
theorem originalQuaternionic_neighbor_of_tensor
    (D : CompactWeightData (originalQuaternionicSymplecticCartanPair p q))
    (δ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) :
    let c := productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
    letI := δ.action
    letI := c
    θ.Occurs (TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      (Fin δ.dim → ℂ) ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ))) →
    D.IsNeighbor δ θ := by
  intro c hocc
  let P := originalQuaternionicSymplecticCartanPair p q
  let hC := quaternionicCompactProductAlgebraicPointsSeparate p q
  letI := P.adjoint
  have hEq : D.noncompact = P.noncompactAdjointSubcomodule hC := by
    apply SetLike.ext
    intro x
    change x ∈ D.noncompact.toSubmodule ↔
      x ∈ (P.noncompactAdjointSubcomodule hC).toSubmodule
    rw [D.noncompact_carrier]
    rfl
  letI := δ.action
  letI := c
  have hh := originalQuaternionic_noncompact_occurrence_of_tensor p q δ θ hocc
  unfold CompactWeightData.IsNeighbor
  exact occurrence_eq_subcomodule p q δ θ D.noncompact
    (P.noncompactAdjointSubcomodule hC) hEq hh

end ClassicalFPP.SectionFive
