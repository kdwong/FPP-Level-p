import AlgebraicFPP.CompactCharacterCommutant

/-! Angular character vectors for commuting Lie algebra summands. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra RationalComodule
namespace CompactCharacter
variable {l : Type} [LieRing l] [LieAlgebra ℂ l] {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : l →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- A summand of a Lie algebra together with a compact character
and an infinitesimal character. The reduction hypothesis concerns
only this summand and its compact subalgebra. -/
structure Factor (l : Type) [LieRing l] [LieAlgebra ℂ l] where
  g : Type
  [ring : LieRing g]
  [algebra : LieAlgebra ℂ g]
  k : Type
  [compactRing : LieRing k]
  [compactAlgebra : LieAlgebra ℂ k]
  incl : g →ₗ⁅ℂ⁆ l
  j : k →ₗ⁅ℂ⁆ g
  ζ : k → ℂ
  χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ
  splits : AdjointSplits j
  central : CentralModuloCharacter j ζ

attribute [instance] Factor.ring Factor.algebra Factor.compactRing Factor.compactAlgebra

namespace Factor
variable (F G : Factor l)

def Character : Prop :=
  HasInfinitesimalCharacter (σ.comp F.incl) F.χ

def Angular (v : V) : Prop :=
  ∀ X, σ (F.incl (F.j X)) v = F.ζ X • v

def Invariant (W : Submodule ℂ V) : Prop :=
  ∀ X v, v ∈ W → σ (F.incl X) v ∈ W

def Orthogonal : Prop := ∀ X Y, ⁅F.incl X,G.incl Y⁆ = 0

theorem commute (h : F.Orthogonal G) (X : F.g) (Y : G.g) (v : V) :
    σ (F.incl X) (σ (G.incl Y) v) = σ (G.incl Y) (σ (F.incl X) v) := by
  have hz := congrArg σ (h X Y)
  rw [σ.map_lie,map_zero,Ring.lie_def] at hz
  exact DFunLike.congr_fun (sub_eq_zero.mp hz) v

theorem angular_smul (v : V) (hv : F.Angular σ v) (c : ℂ) : F.Angular σ (c • v) := by
  intro X
  rw [map_smul,hv,smul_comm c]

theorem angular_generated (h : F.Orthogonal G)
    {W : Submodule ℂ V} (he : ∀ v ∈ W, F.Angular σ v) :
    ∀ v ∈ generated (σ.comp G.incl) W, F.Angular σ v :=
  fun v hv X ↦ generated_eigen _ W _ (F.commute σ G h (F.j X))
    (F.ζ X) (fun u hu ↦ he u hu X) v hv

theorem invariant_generated (h : F.Orthogonal G)
    {W : Submodule ℂ V} (he : F.Invariant σ W) :
    F.Invariant σ (generated (σ.comp G.incl) W) :=
  fun X ↦ generated_invariant _ W _ (F.commute σ G h X) (he X)

theorem in_generators (hc : F.Character σ) {W : Submodule ℂ V}
    (he : ∀ v ∈ W, F.Angular σ v) {w : V} (hw : w ∈ generated (σ.comp F.incl) W)
    (ha : F.Angular σ w) : w ∈ W :=
  generated_character F.j (σ.comp F.incl) F.ζ W F.splits F.central hc he w hw ha

end Factor
end CompactCharacter
end ABPTV

end ClassicalFPP
