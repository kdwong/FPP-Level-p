import ClassicalFPP.SectionTenRealization
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner
import ClassicalFPP.WeaklyGoodRealization

/-! The Levi parameter and the weak inequalities depend only on Lie algebra data. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open LieAlgebra LieModule
namespace ClassicalFPP.SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]

theorem character_of_mono {H : HarishChandraPair K g} {X Y : GK.{0} H} (f : X ⟶ Y)
    [Mono f] {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (h : HasInfinitesimalCharacter Y.lieAction χ) :
    HasInfinitesimalCharacter X.lieAction χ :=
  h.of_injective (GK.linear f) (GK.injective f)
    (SectionThree.intertwines_enveloping_lift X.lieAction Y.lieAction (GK.linear f) (GK.lie f))

variable [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- The Lie-theoretic part of a graded parabolic used for induction.
The degree records the dimension of the compact part of the nilradical. -/
structure ParabolicData (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] where
  C : PositiveCartan g
  grading : C.h
  q : LieSubalgebra ℂ g
  l : LieSubalgebra ℂ g
  cartan_le : C.h ≤ l
  le : l ≤ q
  π : q →ₗ⁅ℂ⁆ l
  retraction : ∀ x : l, π (LieSubalgebra.inclusion le x) = x
  degree : ℕ

namespace ParabolicData
variable (D : ParabolicData g)

open scoped Classical in
def rhoU : Module.Dual ℂ D.C.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : D.C.h.root ↦ 0 < (α.1 D.grading).re), D.C.rootSystem.root α

open scoped Classical in
def rhoL : Module.Dual ℂ D.C.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : D.C.h.root ↦ D.C.rootBase.IsPos α ∧ (α.1 D.grading).re = 0), D.C.rootSystem.root α

def cartanCharacter (ξ : Module.Dual ℂ D.C.h) : D.C.h →ₗ⁅ℂ⁆ ℂ :=
  { (ξ + D.rhoL) with
    map_lie' := by
      intro X Y
      change (ξ + D.rhoL) ⁅X, Y⁆ = ⁅(ξ + D.rhoL) X, (ξ + D.rhoL) Y⁆
      rw [LieModule.IsTrivial.trivial, map_zero]
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

/-- Levi infinitesimal character with the same one-sided projection convention
as in ProperThetaStableParabolic.HasLeviInfinitesimalCharacter. -/
def HasParameter {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : D.l →ₗ⁅ℂ⁆ Module.End ℂ W) (ξ : Module.Dual ℂ D.C.h) : Prop :=
  let U := UniversalEnvelopingAlgebra ℂ D.l
  let i : UniversalEnvelopingAlgebra ℂ D.C.h →ₐ[ℂ] U :=
    UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp (LieSubalgebra.inclusion D.cartan_le))
  let nPlus := (positiveRootSubalgebra D.C.h D.C.positiveElement).comap D.l.incl
  ∃ p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ D.C.h,
    (∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ Submodule.span ℂ
      {t : U | ∃ (Y : nPlus) (v : U), t = UniversalEnvelopingAlgebra.ι ℂ (Y : D.l) * v}) ∧
    HasInfinitesimalCharacter σ ((UniversalEnvelopingAlgebra.lift ℂ (D.cartanCharacter ξ)).comp p)

def WeaklyGood (ξ : Module.Dual ℂ D.C.h) : Prop :=
  ∀ β : {α : D.C.h.root // 0 < (α.1 D.grading).re},
    0 ≤ ((ξ + D.rhoU) (D.C.rootSystem.coroot β.val)).re

theorem parameter_of_mono {H : HarishChandraPair K D.l} {X Y : GK.{0} H}
    (f : X ⟶ Y) [Mono f] {ξ : Module.Dual ℂ D.C.h} (h : D.HasParameter Y.lieAction ξ) :
    D.HasParameter X.lieAction ξ := by
  obtain ⟨p,hp,hχ⟩ := h
  exact ⟨p,hp,character_of_mono f hχ⟩

end ParabolicData
end ClassicalFPP.SectionTen
