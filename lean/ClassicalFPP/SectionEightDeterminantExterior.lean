import ClassicalFPP.SectionEightDeterminantSites
import ClassicalFPP.SectionEightExteriorNeighborWeight

/-! The two compact types in Lemma 8.1. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule ABPTV Areas
namespace StarCoordinates

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r+δ)
  {t ε : ℤ} {μ τ : CompactType A}

local notation "A₁" => ℂ ⊗[ℝ] A

/-- The action on the second type is the tensor product of the
compact character on the first type and the action on the upper
or lower alternating block, according to the sign. -/
def IsDeterminantExterior (t ε : ℤ) (μ τ : CompactType A) : Prop :=
  ∃ (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ (A₁))
      (e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] alternating (Index r δ)),
    (∀ (p : (A₁) →ₐ[ℂ] ℂ) v, b (atPoint p μ.action v) = p (η : A₁) * b v) ∧
    (∀ Z, C.determinantTrace ((t:ℂ)/2) (P.inclusion Z) =
      tangentFunctional (A₁) Z (η : A₁)) ∧
    ∀ (p : (A₁) →ₐ[ℂ] ℂ) v,
      C.exteriorDirection hd (ε:ℝ) (e (atPoint p τ.action v)) =
        p (η:A₁) • atPoint p P.adjoint (C.exteriorDirection hd (ε:ℝ) (e v))

theorem determinant_exterior [P.pairCoordinates.Presentation]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hn : 2 ≤ n) (ht : -1 ≤ t ∧ t ≤ 1)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    (hs : ε = 1 ∨ ε = -1) (he : ε*t ≤ 0) :
    ∃ τ, D.IsHighestWeight τ (C.weight
        (newRow (determinantSites n t) (fun _ ↦ t) n t ε)) ∧
      D.IsNeighbor μ τ ∧ C.IsDeterminantExterior hd t ε μ τ := by
  have W := (determinant_longest (n := n) hn ht).toRetains
  have h := determinant_permitted (n := n) hs he
  obtain ⟨_,τ,hτ,hN⟩ := C.permitted_neighbor hA hK hw W hn h
  obtain ⟨b,η,hb,hη⟩ := W.determinant_character C hA hK hw
  obtain ⟨e,h'⟩ := C.full_exterior_equiv hd hA hK b η hb W hη hn h hτ hN
  exact ⟨τ,hτ,hN,b,η,e,hb,hη,h'⟩

end StarCoordinates

end ClassicalFPP.SectionEight
