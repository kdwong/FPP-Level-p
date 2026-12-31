import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMinimumProjection

/-! The two compact coordinates of a plane exchange. -/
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
def MinimumWeight (J₀ : Representations.{0} A₀) (H : g) (i k : Fin r) (𝔞 : Submodule ℂ g)
    (v : J₀.V) : Prop :=
  ∃ a, ∃ C : Placement H (T₀) a i k, C.emb X ∈ A₀.inclusion.range ∧ C.emb U ∈ A₀.inclusion.range ∧
    (∀ Z ∈ 𝔞, ∀ W, ⁅Z,C.emb W⁆ = 0) ∧
    ∃ (s t : ℤ) (y : ↥(others i k) → ℤ),
      Minimum J₀ T (exchangeTest (fun n : ↥(others i k) ↦ n.val) i k) ((s+2)^2+t^2+∑ j,(y j)^2) ∧
      High (J₀.action.comp C.emb) s t v ∧
        ∀ n, J₀.action ((T₀) (n:↥(others i k)).val) v = (y n:ℂ) • v

private theorem rotation_compact {t : AlgebraicGroupLieAlgebra ℂ A} {Y : g} {a : ℤˣ}
    (h : A₀.inclusion t = (a.val:ℂ) • Y) : Y ∈ A₀.inclusion.range := by
  have hn : (a.val:ℂ) ≠ 0 := Int.cast_ne_zero.mpr a.ne_zero
  exact ⟨(a.val:ℂ)⁻¹ • t, show A₀.inclusion _ = Y by rw [map_smul,h,inv_smul_smul₀ hn]⟩

theorem lowest_of_image (H : g) (i k : Fin r) (𝔞 : Submodule ℂ g)
    (h : LowestInImage f (MinimumWeight T J₀ H i k 𝔞)) : LowestAction T f H i k 𝔞 := by
  intro a C hX hU hZ s t y hm v hv hy hf
  apply h.injective f v hf
  intro e he
  refine ⟨a,C,hX,hU,hZ,s,t,y,hm,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · exact (he _ (rotation_compact C.first) v).trans ((congrArg e hv.left).trans (map_smul e _ v))
  · exact (he _ (rotation_compact C.second) v).trans ((congrArg e hv.right).trans (map_smul e _ v))
  · exact (he _ hX v).trans ((congrArg e hv.first).trans (map_zero e))
  · exact (he _ hU v).trans ((congrArg e hv.second).trans (map_zero e))
  intro n
  exact (he _ ⟨T n.val,rfl⟩ v).trans ((congrArg e (hy n)).trans (map_smul e _ v))

#print axioms lowest_of_image
end PlaneExchange
end ClassicalFPP.SectionSeven
