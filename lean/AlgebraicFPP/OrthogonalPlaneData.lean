import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrthogonalData
import AlgebraicFPP.OrthogonalCenteredWeights
import AlgebraicFPP.OrthogonalReflectedWeights

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
variable {W : Type} [AddCommGroup W] [Module ℂ W]
local notation "E₀" => ambientPresentation P ha


variable {hP : P.AdjointDefinedOverReal} {hn : m+1 ≤ N}
  {σ : RationalRepresentation A W} {T : OrthogonalTypes R σ N}

/-- Reindexing the defining matrices without changing the Lie algebra. -/
def Reindexes (M : Matrices D (m+1) odd) {E : CompactWeightData P}
    (L : Matrices E (m+1) odd) : Prop :=
  ∃ s : Equiv.Perm (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)),
    ∀ X i j, L.phi X i j = M.phi X (s i) (s j)

variable {M : Matrices D (m+1) false}

/-- The real structure, reflection, determinant, and all labels are
unchanged when one exchanges the two isotropic lines of the last plane. -/
theorem orthogonal_data_oriented (G : OrthogonalData R ha M hP hn σ T)
    (L : Matrices M.centeredData (m+1) false)
    (h : L = M.centered ∨ L = M.centered.reflect M.centered_last) :
    ∃ F : OrthogonalData R ha L hP hn σ T,
      F.cover = G.cover ∧ F.conjugation = G.conjugation ∧ M.Reindexes L := by
  have hb : OrthogonalRestriction R ha G.cover L hn T.label := by
    intro μ hμ δ f hf
    have hc := (M.centered_constituent (restrictRow hn μ) δ).mp
      (G.branching μ hμ δ f hf)
    rcases h with rfl|rfl
    · exact hc
    · exact (M.centered.reflected_constituent M.centered_last _ _).mp hc
  refine ⟨{ G with branching := hb },rfl,rfl,?_⟩
  rcases h with rfl|rfl
  · exact ⟨Equiv.refl _,fun _ _ _ ↦ rfl⟩
  · exact ⟨lastPermutation,fun _ _ _ ↦ rfl⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
