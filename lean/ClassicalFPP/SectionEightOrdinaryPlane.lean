import ClassicalFPP.SectionEightSplitPlane
import ClassicalFPP.OrdinaryInductionEvaluation

/-! Both components of the noncompact action on the character section
of normalized algebraic induction. -/
noncomputable section
open CategoryTheory LieAlgebra
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 2750
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation]
  {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "S" => CategoryTheory.Functor.obj (N.parameterFunctor χ hP) Z
local notation "b" => N.parameterEvaluation hP χ Z

/-- Suppose $A=E+F$ is split, with differential $2x$ and modular
half-trace $2ρ$. If the compact coroot acts on the given section by
$2t$, the two coefficients at the identity are $x+ρ+t$ and $x+ρ-t$. -/
theorem ordinary_plane_evaluation {T E F : g} (h : IsSl2Triple T E F)
    (ha : E + F ∈ N.parabolicData.parabolic)
    (hn : T - (E - F) ∈ N.parabolicData.parabolic)
    (hp : Z.action (N.parabolicData.projection ⟨E+F,ha⟩) = 0)
    {x ρ t : ℂ} (hx : χ.differential ⟨E+F,ha⟩ = 2*x)
    (hρ : LinearMap.trace ℂ N.parabolicData.radical.V
      (N.parabolicData.radical.action ⟨E+F,ha⟩) = 4*ρ)
    (s : (S).V) (hs : (S).action T s = (2*t) • s) :
    (b) ((S).action E s) = (x+ρ+t) • (b) s ∧
    (b) ((S).action F s) = (x+ρ-t) • (b) s := by
  let Y : N.parabolicData.parabolic := ⟨T - (E - F),hn⟩
  let D : Module.End ℂ Z.V := Z.action (N.parabolicData.projection Y) +
    (N.halfDensity.differential Y + χ.differential Y) • LinearMap.id
  refine plane_evaluation (S).action (b) h ?_ D ?_ s hs
  · intro v
    have he := N.parameterEvaluation_action hP χ Z ⟨E+F,ha⟩ v
    rw [hp,LinearMap.zero_apply,zero_add,N.halfTrace,hρ,hx] at he
    rw [show (1 / 2 : ℂ) * (4 * ρ) + 2 * x = 2 * (x + ρ) by ring] at he
    exact he
  intro v
  exact N.parameterEvaluation_action hP χ Z Y v

end ClassicalFPP.SectionEight
