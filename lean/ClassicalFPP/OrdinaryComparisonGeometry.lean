import ClassicalFPP.OrdinaryCohomologicalComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

/-! The common Cartan and actual parabolics in the SR--V ordinary-induction comparison. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u

/-- The scheme-theoretic ideal expressing that an actual rational
coaction fixes a specified vector. It determines all components. -/
def vectorFixingIdeal {A V : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ A V) (v : V) : Ideal A :=
  Ideal.span (Set.range fun f : Module.Dual ℂ V ↦
    TensorProduct.lid ℂ A (f.rTensor A (d.coact v - v ⊗ₜ[ℂ] (1 : A))))

/-- The actual Lie centralizer of one specified element. -/
def elementCentralizer {g : Type u} [LieRing g] [LieAlgebra ℂ g] (x : g) :
    LieSubalgebra ℂ g where
  __ := (LieAlgebra.ad ℂ g x).ker
  lie_mem' := by
    intro y z hy hz
    change ⁅x, ⁅y, z⁆⁆ = 0
    change ⁅x, y⁆ = 0 at hy
    change ⁅x, z⁆ = 0 at hz
    rw [leibniz_lie, hy, hz, zero_lie, lie_zero, add_zero]

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "A" => ℂ ⊗[ℝ] A₀

/-- A maximally split Cartan in the prescribed lambda_a Levi. The
ordinary Levi is the actual centralizer of the real split element.
The compact parameter defines exactly the original theta-stable
parabolic, rather than merely a parabolic containing it. -/
structure CartanGeometry (Q : ProperThetaStableParabolic P B)
    (D : CompactWeightData P) (C : BottomLayerCartan D Q)
    (alpha : Module.Dual ℂ D.h) where
  realSplit : g₀
  split_noncompact : P.theta realSplit = -realSplit
  split_in_levi : (1 : ℂ) ⊗ₜ[ℝ] realSplit ∈ Q.l
  cartan : LieSubalgebra ℂ g
  [isCartan : cartan.IsCartanSubalgebra]
  cartan_eq : cartan = Q.l ⊓ elementCentralizer ((1 : ℂ) ⊗ₜ[ℝ] realSplit)
  thetaCartan : cartan ≃ₗ⁅ℂ⁆ cartan
  theta_include : ∀ H, (thetaCartan H : g) = complexificationLieEquiv P.theta H.val
  theta_involutive : Function.Involutive thetaCartan
  split_central : ∀ X : elementCentralizer ((1 : ℂ) ⊗ₜ[ℝ] realSplit),
    ∀ H : cartan, thetaCartan H = -H → ⁅H.val, X.val⁆ = 0
  compactLift : cartan →ₗ[ℂ] D.h
  compactLift_include : ∀ H,
    (((compactLift H : D.h) : P.k) : g) = (1 / 2 : ℂ) • (H.val + (thetaCartan H).val)
  ordinary_roots_real : ∀ beta : cartan.root,
    ∀ H : cartan, H.val = (1 : ℂ) ⊗ₜ[ℝ] realSplit → (beta.1 H).im = 0
  exact_parameter_parabolic : ∀ beta : Q.C.h.root,
    0 ≤ D.weightForm alpha (C.root beta) ↔
      (rootSpace Q.C.h (beta.1 : Q.C.h → ℂ)).toSubmodule ≤ Q.q.toSubmodule

attribute [instance] CartanGeometry.isCartan

namespace CartanGeometry

variable {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h} (G : CartanGeometry Q D C alpha)

abbrev levi : LieSubalgebra ℂ g := elementCentralizer ((1 : ℂ) ⊗ₜ[ℝ] G.realSplit)

theorem cartan_le_levi : G.cartan ≤ Q.l := by rw [G.cartan_eq]; exact inf_le_left

theorem cartan_le_ordinaryLevi : G.cartan ≤ G.levi := by rw [G.cartan_eq]; exact inf_le_right

def splitGrading : G.cartan :=
  ⟨(1 : ℂ) ⊗ₜ[ℝ] G.realSplit, by
    rw [G.cartan_eq]
    exact ⟨G.split_in_levi, by
      change ⁅((1 : ℂ) ⊗ₜ[ℝ] G.realSplit), ((1 : ℂ) ⊗ₜ[ℝ] G.realSplit)⁆ = (0 : g)
      exact lie_self _⟩⟩

/-- The actual complex split Cartan space inside the common Cartan. -/
abbrev splitSpace := Module.End.eigenspace G.thetaCartan.toLinearMap (-1)

def splitInclusion : G.splitSpace →ₗ[ℂ] g :=
  G.cartan.incl.toLinearMap.comp G.splitSpace.subtype

def cartanInParabolic : G.cartan →ₗ⁅ℂ⁆ Q.q :=
  LieSubalgebra.inclusion (G.cartan_le_levi.trans Q.levi_le_parabolic)

def lambda : Module.Dual ℂ G.cartan := alpha.comp G.compactLift

/-- The actual half trace on the original theta-stable nilradical. -/
def rhoU : Module.Dual ℂ G.cartan :=
  (1 / 2 : ℂ) • (LinearMap.trace ℂ Q.u).comp
    (Q.radicalAction.toLinearMap.comp G.cartanInParabolic.toLinearMap)

end CartanGeometry
end ClassicalFPP.OrdinaryInduction.SRV
