import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrdinaryFamily
import AlgebraicFPP.PlaneCompactFrobenius
import AlgebraicFPP.PlaneCompactRows

/-! The mixed family at the prescribed irreducible module. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 640000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory LieAlgebra OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A) [MeasurableSpace K.K] [BorelSpace K.K]
  {μ : CompactType A}

variable [PreconnectedSpace K.K] {B m : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing m] [LieAlgebra ℂ m] {M : GKCoordinates B m} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (ν ξ : Dual ℂ a)
  {X : HC.{0} ρ.pair}

local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ
local notation "ray₀" => ordinaryRay N Z (splitLine N S ν ξ)
local notation "p" => N.parabolicData.parabolic
local notation "ζₜ" t:max => splitLine N S ν ξ ((t : Ray).val : ℂ)

/-- The compact restriction and detection statements for the moving
family follow from the two rows and the Levi actions. -/
theorem plane_family_of_admissible {r : ℕ} {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}
    {τ : CompactType A}
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g)) (hr : ∀ x, ζ (complexificationConjugation g x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hZ : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    (W : InducingWeight N Z S ν ξ)
    (hs : Simple X) (hsub : Representations.IsSubquotient (obj X) ((ray₀) origin))
    (ho : μ.Occurs (obj X).coaction)

    (R : CompactPlaneRows l I j (adjointAt K.complexPoints P.pairCoordinates)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ) ζ (planeSource N μ) Z.coaction) :
    ∃ (J : Ray → HC.{0} ρ.pair) (F : Family P K.complexPoints (ray₀) (fun t ↦ obj (J t)) μ),
      J origin = X ∧ PlaneTest l I j (restriction F.action)
        (typeAt K.complexPoints μ) (typeAt K.complexPoints τ) := by
  obtain ⟨J,F,hJ,hζ₀,q,hq⟩ :=
    ordinary_family_of_admissible K N Z S ν ξ hP h24 hspan hinter hproj ζ hr hk hζ hZ hf W hs hsub ho
  let _ := planeSource N μ
  let _ := Z.coaction
  obtain ⟨φ,hi,he⟩ := plane_copies N Z K.complexPoints K.separating (splitLine N S ν ξ)
    (S.compact_trivial _) F.real F.action q (hq origin) μ
  rw [← hζ₀] at R
  exact ⟨J,F,hJ,CompactPlaneRows.test (C := restriction F.action) R q.toLinearMap φ hi he⟩

#print axioms plane_family_of_admissible
end ClassicalFPP.SectionSeven
