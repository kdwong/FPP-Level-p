import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.InductionPairs
import AlgebraicFPP.StarInflatedCoordinates
import AlgebraicFPP.RationalMatrixBasis
import AlgebraicFPP.StarDefiningProjection

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven SectionSix LieAlgebra Matrix
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)

local notation "I" => Fin n ⊕ Fin n
local notation "γ" => CoordinateConjugation.complexification A

variable {B : Type} [CommRing B] [HopfAlgebra ℝ B] (p : Inflation A B)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) V) (b : Basis (Fin n ⊕ Fin n) ℂ V)

/-- The differential equality on the graph is sufficient to construct
the defining projection. The kernel has exponent at most two by
the lifted diagonal torus. -/
theorem defining_projection_on_cover [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
    (hD : D.HasKillingNorm) (T : SpinTorus (p.weights D) C.axes)
    (hk : ∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))
    (h : letI := d
         ∀ X, LinearMap.toMatrix b b (lieAction V X) =
           (C.phi ((p.upstairs P).inclusion X)).val) :
    Nonempty (DefiningProjection (p.upstairs P) C.phi) := by
  letI := ambientPresentation (p.upstairs P) hb
  refine (C.onCover p).exists_defining_projection_of_axis hB hk hb
    (onCover_norm p hD) T.toTorusMap ?_
  obtain ⟨d', hd⟩ := CompactFactor.comodule_in_basis d b
  letI := d
  letI := d'
  refine ⟨d',fun X ↦ ?_⟩
  rw [hd, h]
  rfl

end ClassicalFPP.SectionEight.StarCoordinates
