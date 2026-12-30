import AlgebraicFPP.Symplectic.QuaternionicPartitionLie
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.Symplectic.TranslatedParabolic
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionTenRealDescent

/-! The complementary symplectic Levi in real compact coordinates. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "g[" a "," b "]" => quaternionicSymplecticRealLie (ε[a,b])
local notation "G[" a "," b "]" => ℂ ⊗[ℝ] (g[a,b])
local notation "P[" a "," b "]" => originalQuaternionicSymplecticCartanPair a b
local notation "E[" a "," b "]" => quaternionicSymplecticComplexification (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "H[" a "," b "]" => quaternionicDiagonalGrading (ε[a,b])
  (signaturePlaneSign_square _ _)

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private theorem real_algebra {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (P[p,q]) B) [Q.ambientPair.Presentation] :
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A),
      Nonempty (B ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)) := by
  let W := (inferInstance : Q.ambientPair.Presentation)
  letI := W.pair.group.finiteType
  letI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective W.coord.symm.toAlgEquiv.toAlgHom W.coord.symm.surjective
  let a := Q.compactLeviCoordinateConjugation (originalQuaternionicSymplecticCartanPair_real p q)
  obtain ⟨A,_,_,⟨e⟩⟩ := a.exists_real_form
  exact ⟨A,_,_,⟨e.symm⟩⟩

theorem real_complement (γ : Weight u) (η : Weight v) (hγ : Antitone γ) (hη : Antitone η)
    (i : I[u,v]) :
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A)
      (V : ProperThetaStableParabolic (P[u,v]) (ℂ ⊗[ℝ] A)) (_ : V.ambientPair.Presentation),
      V.grading.val = H[u,v] (quaternionicContentCoordinates γ η) := by
  let U := quaternionicContentProperParabolic γ η hγ hη i
  obtain ⟨A,_,_,⟨e⟩⟩ := real_algebra U
  exact ⟨A,_,_,U.translated e,inferInstance,rfl⟩

end ClassicalFPP.SectionFive
