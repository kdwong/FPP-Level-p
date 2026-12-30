import AlgebraicFPP.HCForms
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.SectionFourCentralWeights
import ClassicalFPP.LieEigenvalueCoset

/-! A congruence between the highest weights of any two occurring
compact types of one irreducible Harish--Chandra module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {X : HC.{0} ρP.pair} {μ ν : CompactType A₀} {χ ψ : Dual ℂ D.h}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "A" => ℂ ⊗[ℝ] A₀

theorem occurring_highest_vector (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hχ : D.IsHighestWeight μ χ) (T : D.h) :
    ∃ v : X.obj.V, v ≠ 0 ∧ X.obj.lieAction ((T : P.k) : 𝔤) v = χ T • v := by
  obtain ⟨u,hu,he,_⟩ := hχ
  rw [← P.compactTangentEquiv_inclusion (T : P.k)]
  exact ClassicalFPP.SectionFour.exists_occurring_tangent_eigenvector (ABPTV.inCoordinates ρP X)
    ⟨μ.dim,μ.action,μ.simple⟩ ho (P.compactTangentEquiv T) (χ T) u hu (he T)

theorem occurring_highest_coset
    (hA : AlgebraicPointsSeparate (A)) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hχ : D.IsHighestWeight μ χ) (ho' : ν.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hψ : D.IsHighestWeight ν ψ) (T : D.h) (d : ℂ)
    (hs : (⨆ m : ℤ, (LieAlgebra.ad ℂ (𝔤) ((T : P.k) : 𝔤)).eigenspace (d * (m : ℂ))) = ⊤) :
    ∃ m : ℤ, ψ T = χ T + d * (m : ℂ) := by
  have : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let : LieRingModule (𝔤) X.obj.V := LieRingModule.compLieHom X.obj.V X.obj.lieAction
  let : LieModule ℂ (𝔤) X.obj.V := LieModule.compLieHom X.obj.V X.obj.lieAction
  let : LieModule.IsIrreducible ℂ (𝔤) X.obj.V :=
    (ABPTV.inCoordinates ρP X).lieIrreducible_of_connected hA hconn hX
  obtain ⟨v,hv,he⟩ := occurring_highest_vector ho hχ T
  obtain ⟨w,hw,hf⟩ := occurring_highest_vector ho' hψ T
  exact eigenvalue_mem_coset_of_irreducible ((T : P.k) : 𝔤) d (χ T) (ψ T) hs v w hv hw he hf

end ClassicalFPP.SectionSeven
