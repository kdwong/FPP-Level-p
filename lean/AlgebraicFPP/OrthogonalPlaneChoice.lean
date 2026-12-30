import SharedGK.Modules.Basic
import AlgebraicFPP.RealChamberChoice
import AlgebraicFPP.OrthogonalPlaneData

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

/-- One orthogonal group suffices for all lowest types. The orientation
chosen for the final plane only reindexes the defining matrices. -/
theorem choose_planes_with_cover (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
    (U : CompactTorusMap D M.axes 1) (hN : N = 2*(m+1) + odd.toNat)
    (G : OrthogonalData R ha M hP hn σ T) (horb : P.CompactOrbits)
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} (Λ : C.DominantRealParameter) :
    ∃ (E : CompactWeightData P) (L : Matrices E (m+1) odd)
      (F : OrthogonalData R ha L hP hn σ T)
      (η : L.fullCartan.DominantRealParameter) (δ : CompactType A₀) (μ : Fin N → ℕ),
      F.cover = G.cover ∧ F.conjugation = G.conjugation ∧ M.Reindexes L ∧
      E.HasKillingNorm ∧ η.centralCharacter = Λ.centralCharacter ∧
      Admissible N μ ∧ column μ 1 ≤ m+1 ∧
      E.IsLowest (Representations.coaction (P := P.pairCoordinates)
        (R := ambientPresentation P ha) X.obj) δ ∧
      E.IsHighestWeight δ (weight L.q (planeRow hN μ)) ∧
      ABPTV.firstLevel (ambientPresentation P ha) E X = ABPTV.firstLevel (ambientPresentation P ha) D X := by
  letI := ambientPresentation P ha
  cases odd with
  | true =>
    let Y := inCoordinates (P := P.pairCoordinates) (ambientPresentation P ha) X
    letI : Nontrivial Y.V :=
      ((inCoordinates_simple (P := P.pairCoordinates) (ambientPresentation P ha) X).mp hX).1
    obtain ⟨δ,μ,hm,hs,hl,hμ⟩ := M.exists_odd_partition hD U hN Y.coaction
    obtain ⟨η,e,_⟩ := PositiveCartan.existsUnique_dominantParameter M.fullCartan Λ
    exact ⟨D,M,G,η,δ,μ,rfl,rfl,⟨Equiv.refl _,fun _ _ _ ↦ rfl⟩,hD,e,hm,hs,hl,hμ,rfl⟩
  | false =>
    obtain ⟨L,δ,μ,hL,hm,hs,hl,hμ⟩ :=
      M.exists_oriented_partition (R := ambientPresentation P ha) hD U hN X hX
    obtain ⟨η,e,_⟩ := PositiveCartan.existsUnique_dominantParameter L.fullCartan Λ
    obtain ⟨F,hF,hΓ,hs₀⟩ := orthogonal_data_oriented R ha G L hL
    exact ⟨M.centeredData,L,F,η,δ,μ,hF,hΓ,hs₀,M.centered_norm hD,e,hm,hs,hl,hμ,
      firstLevel_independent horb (M.centered_norm hD) hD (ambientPresentation P ha) X⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
