import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpectrumMinimum
import AlgebraicFPP.PlaneExchangeAtWall
import AlgebraicFPP.PlaneEndAtWall

/-! The lowest-type clause for a normalized intertwiner in compact weight coordinates. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]


open PlaneRotation OrdinaryGrading OrdinaryGrading.PairedLines
variable {J₀ J₁ : Representations.{0} A₀}
  {r : ℕ} (T : Fin r → AlgebraicGroupLieAlgebra ℂ A)
  (f : J₀ ⟶ J₁)

local notation "T₀" => fun n ↦ A₀.inclusion (T n)
local notation "d₀" => fun n ↦ J₀.action ((T₀) n)

namespace PlaneExchange
/-- Injectivity on lowest compact types in the two circle coordinates of
the four-dimensional summand and all other circle coordinates. -/
def LowestAction (H : g) (i k : Fin r) (𝔞 : Submodule ℂ g) : Prop :=
  ∀ a, ∀ C : Placement H (T₀) a i k, C.emb X ∈ A₀.inclusion.range → C.emb U ∈ A₀.inclusion.range →
    (∀ Z ∈ 𝔞, ∀ W, ⁅Z,C.emb W⁆ = 0) →
    ∀ (s t : ℤ) (y : ↥(others i k) → ℤ),
      Minimum J₀ T (exchangeTest (fun n : ↥(others i k) ↦ n.val) i k) ((s+2)^2+t^2+∑ j,(y j)^2) →
      ∀ v, High (J₀.action.comp C.emb) s t v →
        (∀ n, (d₀) (n:↥(others i k)).val v = (y n:ℂ) • v) →
        linearMap f v = 0 → v = 0

end PlaneExchange

namespace PlaneEnd
open SpinClifford
variable {I : Type} [Fintype I] {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Injectivity on lowest types with odd spin, in the even and unchanged circle coordinates. -/
def LowestAction (E : g) (K : I → I → g) (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (U : Finset I) (θ : ℂ) (b : ℕ) (i : Fin r) : Prop :=
  ∀ (a : ℤˣ) (q : ℝ) (y : ↥(others i i) → ℤ),
    Minimum J₀ T (oddTest (fun n : ↥(others i i) ↦ n.val) i b)
      (q^2 + oddNorm (b := b) 0 + ((∑ j,(y j)^2 : ℤ):ℝ)) →
    ∀ p : X →ₗ[ℂ] J₀.V, Row F U (J₀.action E) (actionK J₀.action K) (a.val*θ) (q:ℂ) p →
      (∀ n s, (d₀) (n:↥(others i i)).val (p s) = (y n:ℂ) • p s) →
      (∀ s, linearMap f (p s) = 0) → p = 0

end PlaneEnd
#print axioms PlaneExchange.LowestAction
#print axioms PlaneEnd.LowestAction
end ClassicalFPP.SectionSeven
