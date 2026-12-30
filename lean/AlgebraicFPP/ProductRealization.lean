import AlgebraicFPP.RealStabilizer
import ClassicalFPP.SectionTenProductWeaklyGood
import ClassicalFPP.SectionTenProductSeparation

/-! A weakly good realization of a tensor product from either factor. -/
noncomputable section
open Langlands.HarishChandra LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open SectionTen CategoryTheory
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} [ρ : R.pairCoordinates.Presentation] {P : CartanPair A g} {S : CartanPair B h} [σ : S.pairCoordinates.Presentation]

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


open RationalComodule


variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {F : RealFactors R P S} (b : CompactFactors F)
  (hU : AlgebraicPointsSeparate (ℂ ⊗[ℝ] U))
  (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))

/-- A proper weakly good realization of the first factor persists after tensoring
by an irreducible Harish–Chandra module with infinitesimal character. The two
orders of the factors need not coincide with the order in the ambient group. -/
theorem product_realization
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B)) (hP : P.AdjointDefinedOverReal)
    (X : HC.{0} ρ.pair) (Y : HC.{0} (ambient P ha)) (Z : HC.{0} σ.pair) :
    letI := ambientPresentation P ha
    (X.obj ≅ b.identify.pull hU
      (productPairTensor P.pairCoordinates S.pairCoordinates hJ Y.obj Z.obj)) →
    Simple Y → Simple Z →
    ∀ (D : PositiveCartan (ℂ ⊗[ℝ] h)) (ν : Module.Dual ℂ D.h),
      HasInfinitesimalCharacter Z.obj.lieAction (D.centralCharacter ν) →
      HasProperWeaklyGoodRangeRealization (P := P) (ambientPresentation P ha) Y →
      HasProperWeaklyGoodRangeRealization (P := R) ρ X := by
  letI := ambientPresentation P ha
  intro e iY iZ D ν hν h
  obtain ⟨I,hI,hHopf,Q,hd,hQ⟩ := real_levi_realization ha hP Y iY h
  letI := restrictedPresentation Q hd
  obtain ⟨W₀,μ,hW,iW,hμ,hr,hi⟩ := hQ
  letI := finiteType_levi Q
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) :=
    (ambientPresentation P ha).separates
  have hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] I) :=
    (restrictedPresentation Q hd).separates
  exact b.weakly_good hU Q D hA hB hp hJ (separates_product hp hB) hb W₀ Z.obj X Y.obj
    e hW (inCoordinates_hc (P := S.pairCoordinates) σ Z) iW
    ((inCoordinates_simple (P := S.pairCoordinates) σ Z).mp iZ) μ ν hμ hν hr hi

end ClassicalFPP.ABPTV
