import AlgebraicFPP.SpinOrdinaryFamily
import AlgebraicFPP.CartanTwistGroups

/-! On the ordinary ray it is enough to know the Hermitian criterion
for the chosen constituents containing the spin type. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]

local notation "p" => N.parabolicData.parabolic
variable {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A}
  {allowed : CompactType A → Prop}

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : OrdinaryInduction.SplitData N a)
  (ν ξ : Dual ℂ a)

variable (hP : P.AdjointDefinedOverReal) (ζ : Dual ℂ (ℂ ⊗[ℝ] g₀))

/-- The criterion is restricted to the particular one-dimensional
inducing coefficient and the indicated moving compact type. -/
def SpinLineCriterion (d : ℕ) (I : Finset (Fin c)) (μ : CompactType A)
    (allowed : CompactType A → Prop) : Prop :=
  (p).toSubmodule ⊔ P.k.toSubmodule = ⊤ →
  (∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range) →
  Function.Surjective N.parabolicData.projection →
  (∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x)) →
  (∀ x : P.k, ζ x.val = 0) →
  (∀ x : p, ζ x.val = ξ (S.projection x)) →
  finrank ℂ Z.V = 1 → InducingWeight N Z S ν ξ →
  ∀ (J : Ray → HC.{0} ρP.pair),
    (∀ t, Simple (J t)) →
    (∀ t, Representations.IsSubquotient (ABPTV.inCoordinates ρP (J t))
      (ordinaryRay N Z (splitLine N S ν ξ) t)) →
    (∀ t, μ.Occurs (ABPTV.inCoordinates ρP (J t)).coaction) →
    OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed →
    ∀ t, HermitianCriterionAt (P := P) hP (ABPTV.inCoordinates ρP (J t))

theorem spinLineCriterion_of_pairing
    (hC : ABPTV.CompactRealFormPairingStatement (R := ρP) P) :
    SpinLineCriterion N Z K S ν ξ hP ζ d I μ allowed := by
  intro hspan _ hproj _ _ _ hZ W J hs hsub _ _
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  exact hermitianCriterionOnLine_of_statement N Z K S ν ξ J hP
    (K.hermitianCriterion hP hC) hspan hproj hZ W hs hsub

end ClassicalFPP.SectionSeven
