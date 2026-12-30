import ClassicalFPP.SectionNineAngularCartan

/-! Reordering the diagonal entries within a factor leaves its grading
unchanged. A parameter on the semisimple Lie algebra is determined by
the differences of the reordered entries. -/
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

/-- A permutation preserving each of the two signed lists of each factor. -/
def WithinLists (σ : Equiv.Perm ι) : Prop :=
  ∀ k b i, ∃ j, σ (D.index k b i) = D.index k b j

theorem withinLists_one : D.WithinLists 1 := fun _ _ i ↦ ⟨i,rfl⟩

variable {D} {σ : Equiv.Perm ι}

theorem WithinLists.grade (h : D.WithinLists σ) (i : ι) : a (σ i) = a i := by
  obtain ⟨k,b,l,rfl⟩ := D.cover i
  obtain ⟨j,hj⟩ := h k b l
  rw [hj,D.angular,D.angular]

theorem WithinLists.opposite (h : D.WithinLists σ) (z : ι → ℝ)
    (hz : ∀ k b i j, z (D.index k (!b) i) = -z (D.index k b j)) (i : ι) :
    z (σ i) = z i := by
  obtain ⟨k,b,l,rfl⟩ := D.cover i
  obtain ⟨j,hj⟩ := h k b l
  rw [hj]
  exact neg_injective ((hz k b l j).symm.trans (hz k b l l))

end SpectralData

namespace Angular
variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {D : SpectralData Λ a κ} (F : Angular P C D)
  {σ : Equiv.Perm ι}

/-- Relabel the diagonal linear forms. The original grading and every
compact grading arising in the separation argument must be preserved. -/
def reindex (hg : ∀ i, a (σ i) = a i)
    (hp : ∀ z : ι → ℝ,
      (∀ k b i j, z (D.index k (!b) i) = -z (D.index k b j)) →
      (∀ k b i, (D.factor k).kind = .real ∨ (D.factor k).kind = .quaternionic →
        z (D.index k b i) = 0) →
      ∀ i, z (σ i) = z i) : Angular P C D where
  H₀ := F.H₀
  e i := F.e (σ i)
  coroot α i j hij hr k := by
    rw [F.coroot α (σ i) (σ j) (σ.injective.ne hij) hr (σ k)]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  roots α := by
    obtain ⟨i,j,hij,hr⟩ := F.roots α
    exact ⟨σ.symm i,σ.symm j,σ.symm.injective.ne hij,by simpa only [Equiv.apply_symm_apply] using hr⟩
  differences i j hij := F.differences _ _ (σ.injective.ne hij)
  character := F.character
  shift := F.shift
  exponents := F.exponents
  center := F.center
  grades i := (F.grades _).trans (congrArg (· + F.center) (hg i))
  compact z hz hr := by
    obtain ⟨H,T,s,hT,hH⟩ := F.compact z hz hr
    refine ⟨H,T,s,hT,?_⟩
    intro i
    rw [hH,hp z hz hr]

/-- A choice of ordering of the coordinates in each signed factor.
The spectral lists themselves remain in decreasing order. -/
def reorder (h : D.WithinLists σ) : Angular P C D :=
  F.reindex h.grade (fun z hz _ ↦ h.opposite z hz)

/-- Equality of all coroot evaluations suffices, including for an empty
root system. Thus the calculation is independent of a common scalar shift. -/
theorem parameter_eq (ξ : Module.Dual ℂ C.h)
    (he : ∀ α i j, i ≠ j → C.rootSystem.root α = F.e i - F.e j →
      C.rootSystem.coroot' α ξ = F.character i - F.character j) : F.parameter = ξ := by
  apply C.rootSystem.toPerfPair.injective
  apply LinearMap.ext_on (s := Set.range C.rootSystem.coroot) (by simp)
  rintro _ ⟨α,rfl⟩
  obtain ⟨i,j,hij,hr⟩ := F.roots α
  exact (F.parameter_coroot α i j hij hr).trans (he α i j hij hr).symm

theorem reordered_parameter (h : D.WithinLists σ) (ξ : Module.Dual ℂ C.h)
    (he : ∀ α i j, i ≠ j → C.rootSystem.root α = F.e (σ i) - F.e (σ j) →
      C.rootSystem.coroot' α ξ = F.character i - F.character j) :
    (F.reorder h).parameter = ξ := (F.reorder h).parameter_eq ξ he

end Angular
end ClassicalFPP.SectionNine
