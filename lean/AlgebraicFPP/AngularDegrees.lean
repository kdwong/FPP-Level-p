import ClassicalFPP.SectionNineAngularPermutation

/-! Coordinates in the zero angular eigenspace can be permuted freely,
including between the two quaternionic shifts or the two real parities. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ}
local notation "𝔤" => ℂ ⊗[ℝ] g₀

namespace SpectralData
variable (D : SpectralData Λ a κ)

/-- Each signed nonzero angular degree labels exactly one list.
The only factors with angular degree zero are the real and quaternionic
residual factors. -/
def DistinctDegrees : Prop :=
  (∀ k b, (D.factor k).mean b = 0 →
    (D.factor k).kind = .real ∨ (D.factor k).kind = .quaternionic) ∧
  ∀ k l b d, (D.factor k).mean b = (D.factor l).mean d →
    (D.factor k).mean b ≠ 0 → k = l ∧ b = d

variable {D}

theorem DistinctDegrees.constant (h : D.DistinctDegrees)
    (z : ι → ℝ)
    (hz : ∀ k b i j, z (D.index k (!b) i) = -z (D.index k b j))
    (hr : ∀ k b i, (D.factor k).kind = .real ∨ (D.factor k).kind = .quaternionic →
       z (D.index k b i) = 0) {i j : ι} (he : a i = a j) : z i = z j := by
  obtain ⟨k,b,p,rfl⟩ := D.cover i
  obtain ⟨l,d,q,rfl⟩ := D.cover j
  rw [D.angular,D.angular] at he
  by_cases hm : (D.factor k).mean b = 0
  · rw [hr k b p (h.1 k b hm), hr l d q (h.1 l d (he.symm.trans hm))]
  obtain ⟨rfl,rfl⟩ := h.2 k l b d he hm
  exact neg_injective ((hz k b p p).symm.trans (hz k b p q))

end SpectralData

namespace Angular
variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {D : SpectralData Λ a κ} (F : Angular P C D)
  {σ : Equiv.Perm ι}

/-- Reorder the coordinates in each eigenspace of the original angular grading. -/
def reorderGrade (h : D.DistinctDegrees) (hg : ∀ i, a (σ i) = a i) :
    Angular P C D :=
  F.reindex hg (fun z hz hr i ↦ h.constant z hz hr (hg i))

theorem reorderGrade_parameter (h : D.DistinctDegrees) (hg : ∀ i, a (σ i) = a i)
    (ξ : Module.Dual ℂ C.h)
    (he : ∀ α i j, i ≠ j → C.rootSystem.root α = F.e (σ i) - F.e (σ j) →
      C.rootSystem.coroot' α ξ = F.character i - F.character j) :
    (F.reorderGrade h hg).parameter = ξ :=
  (F.reorderGrade h hg).parameter_eq ξ he

end Angular
end ClassicalFPP.SectionNine
