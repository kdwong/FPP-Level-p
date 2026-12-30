import SharedGK.Modules.Basic
import AlgebraicFPP.AngularCrossings
import AlgebraicFPP.AngularChamber
import AlgebraicFPP.AngularGeneric

/-! Passage between opposite split chambers, at the level of the
equations characterizing ordinary parabolic evaluation. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (P : GKCoordinates A g) [P.Presentation]
    (r : A →ₐ[ℂ] B) {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ B W) (θ : g ≃ₗ⁅ℂ⁆ g)
    {M : Type} [AddCommGroup M] [Module ℂ M] (v : M →ₗ[ℂ] Dual ℂ C.h)

/-- The compact angular generators have common spectral bounds on
all rational representations. The inducing compact subgroup preserves
each such generator up to sign. -/
def AngularRoots : Prop :=
  ∀ i : Pos C, ∃ R : RootPair C i θ,
    PreservesLine P r (angular R.E R.F) ∧
    ∃ D : Set ℂ, D.Countable ∧
      ∀ X : Representations.{0} P, Weights (X.action (angular R.E R.F)) D

/-- The variation of the split parameter is nonconstant in each
coroot direction. -/
def Varies : Prop :=
  ∀ i : Pos C, ∃ z : M, v z (coroot C i) ≠ 0

def stage (S : Finset (Pos C)) (z : M) : Condition P W :=
  Chamber P r d C.h (v z + half C S) (nil C S)

variable {θ}

theorem adjacent_stage (T : C.h) (ht : Function.Injective (fun j ↦ crossing C j T)) (i : Pos C)
    (hg : ∃ R : RootPair C i θ,
      PreservesLine P r (angular R.E R.F) ∧
      ∃ D : Set ℂ, D.Countable ∧
        ∀ X : Representations.{0} P, Weights (X.action (angular R.E R.F)) D)
    (hv : ∃ z : M, v z (coroot C i) ≠ 0) :
    let S := earlier (fun j ↦ crossing C j T) i
    Generic (fun z ↦ Changes (stage C P r d v S z) (stage C P r d v (insert i S) z)) := by
  intro S
  obtain ⟨R,hr,D,hD,hw⟩ := hg
  let H := coroot C i
  let L : Dual ℂ M := (Dual.eval ℂ C.h H).comp v
  have hl : L ≠ 0 := by
    obtain ⟨z,hz⟩ := hv
    exact fun he ↦ hz (LinearMap.congr_fun he z)
  have hi : i ∉ S := by simp [S,earlier]
  let U := point C T (crossing C i T)
  have h₀ : (root C i U).re = 0 := root_on_wall C i T
  obtain ⟨h₁,h₂⟩ := crossing_nilradicals C T ht i R
  apply (generic_angular L hl (half C S H - 1) D hD).mono
  intro z hz
  change v z H + (half C S H - 1) ∉ exceptional D at hz
  have he : v z + half C (insert i S) = v z + half C S - root C i := by
    rw [half_insert C S i hi, add_sub_assoc]
  unfold stage
  rw [h₁,h₂,he]
  refine adjacent_change r d C.h (root C i) (v z + half C S) (positive C U)
    H R.E R.F (root_coroot C i) R.triple hr (R.stabilizes U h₀)
    R.hyperplane D hw ?_
  rw [LinearMap.add_apply, add_sub_assoc]
  exact hz

/-- Simultaneous changes to the opposite chamber away from a
countable union of translates of finitely many root hyperplanes. -/
theorem opposite_chamber (hg : AngularRoots C P r θ) (hv : Varies C v) :
    Generic (fun z ↦ Changes (Chamber P r d C.h (v z + C.rho) (positive C C.positiveElement))
      (Chamber P r d C.h (v z - C.rho) (positive C (-C.positiveElement)))) := by
  obtain ⟨T,ht⟩ := exists_simple_crossings C
  have he : Generic (fun z ↦ Changes (stage C P r d v ∅ z) (stage C P r d v Finset.univ z)) := by
    apply ordered_induction (fun j ↦ crossing C j T) ht
      (p := fun S ↦ Generic (fun z ↦ Changes (stage C P r d v ∅ z) (stage C P r d v S z)))
    · exact Generic.all fun _ ↦ Changes.refl _
    intro i ih
    have hd : (fun a b : Pos C ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Pos C)) := Subsingleton.elim _ _
    rw [hd]
    exact (ih.and (adjacent_stage C P r d v T ht i (hg i) (hv i))).mono
      (fun _ h ↦ h.1.trans h.2)
  simpa only [stage,nil_empty,nil_univ,half_empty,half_univ,sub_eq_add_neg] using he

end ClassicalFPP.OrdinaryInduction.Angular
