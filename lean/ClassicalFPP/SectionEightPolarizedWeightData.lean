import ClassicalFPP.SectionEightPolarizedRoots

/-! Normalized compact parameters of the quaternionic orthogonal pair. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {n : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "color" => side (n := n)

namespace PolarizedCoordinates
variable (E : PolarizedCoordinates P n)

theorem coordinates_of_cartan (D : CompactWeightData P)
    (t : LieSubalgebra ℂ P.k) (u : t) (b : t ≃ₗ[ℂ] (Fin n → ℂ))
    (hd : ∀ X : t, (E.phi X.val.val).val = diagonal (diagonalEntries (b X)))
    (ho : StrictAnti fun i ↦ (b u i).re) (ht : D.h = t)
    (hu : D.positiveElement.val = u.val) :
    ∃ C : StarCoordinates D n, C.phi = E.phi := by
  subst t
  have he : D.positiveElement = u := Subtype.ext hu
  refine ⟨⟨E.phi,E.theta,b,hd,?_⟩,rfl⟩
  rwa [he]

variable [P.pairCoordinates.Presentation]

/-- The compact ordering and the invariant weight form are intrinsic to
the polarized pair. The defining embedding of the Lie algebra is unchanged. -/
theorem weight_data (hp : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hk : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1) :
    ∃ (D : CompactWeightData P) (C : StarCoordinates D n),
      D.HasKillingNorm ∧ C.phi = E.phi := by
  letI := E.cartan
  let T := E.coords.symm (fun i ↦ -(i.val : ℂ))
  have ht : StrictAnti fun i ↦ (E.coords T i).re := by
    intro i j hij
    simp only [T,E.coords.apply_symm_apply,Complex.neg_re,Complex.natCast_re,neg_lt_neg_iff]
    exact_mod_cast (show i.val < j.val from hij)
  obtain ⟨D,hd,hu,hD⟩ := CompactFactor.compact_data E.torus E.conjugate_mem hp hk T
    (E.regular T ht) E.imaginary_triples
  obtain ⟨C,hC⟩ := E.coordinates_of_cartan D E.torus T E.coords E.diag ht hd hu
  exact ⟨D,C,hD,hC⟩

end PolarizedCoordinates

end ClassicalFPP.SectionEight
