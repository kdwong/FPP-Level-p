import AlgebraicFPP.UnitaryPrincipalCharacter
import AlgebraicFPP.SubquotientInfinitesimalCharacter

/-! Infinitesimal characters of unitary principal subquotients. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The labelled infinitesimal character on each block passes to any
subquotient after the common determinant translation. -/
theorem principal_subquotient_character (u : ℝ)
    (Z Y : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) (hY : GK.IsSubquotient Y Z) :
    Q.HasBlockCharacter u (Q.translated u Y) := by
  obtain ⟨S,i,r,hi,hr⟩ := hY
  have ht {U V : Representations.{0} Q.leviPair} (j : U ⟶ V) (X : Q.levi) (v : U.V) :
      GK.linear j (Q.translated u U X v) = Q.translated u V X (GK.linear j v) := by
    rw [Q.translated_apply,Q.translated_apply,map_add,map_smul]
    exact congrArg (· + _) (GK.lie j X v)
  have hS := Q.block_character_of_injection (ρ := Q.translated u S)
    (GK.linear i) (GK.injective i) (ht i) (Q.translated_character u Z hZ)
  obtain ⟨σ,hs,hχ⟩ := hS
  refine ⟨σ,hs,fun k ↦ ?_⟩
  let a := Q.blockInclusion σ k hs
  have he (x v) : GK.linear r (((Q.translated u S).comp a) x v) =
      ((Q.translated u Y).comp a) x (GK.linear r v) := ht r (a x) v
  dsimp only
  intro z v
  have surj : Function.Surjective (GK.linear r) := GK.surjective r
  obtain ⟨w,rfl⟩ := surj v
  have he' := SectionThree.intertwines_enveloping_lift ((Q.translated u S).comp a)
    ((Q.translated u Y).comp a) (GK.linear r) he (z : UniversalEnvelopingAlgebra ℂ _) w
  exact he'.symm.trans ((congrArg (GK.linear r) (hχ k z w)).trans (map_smul _ _ _))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
