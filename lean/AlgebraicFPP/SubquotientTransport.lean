import SharedGK.Subquotients.Subobjects
import SharedGK.Subquotients.SubquotientCriterion
import SharedGK.CharacterTwists.Characters

/-! Transport of algebraic subquotients by exact functors and character twists. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
variable {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {X Y : Representations.{0} P}

namespace Representations.IsSubquotient

theorem map (hXY : Representations.IsSubquotient X Y)
    (Φ : Representations.{0} P ⥤ Representations.{0} Q)
    [Φ.PreservesMonomorphisms] [Φ.PreservesEpimorphisms] :
    Representations.IsSubquotient (Φ.obj X) (Φ.obj Y) := by
  obtain ⟨N,i,q,hi,hq⟩ := hXY
  letI : Mono i := GK.mono_of_injective i hi
  letI : Epi q := GK.epi_of_surjective q hq
  exact ⟨Φ.obj N,Φ.map i,Φ.map q,GK.injective _,GK.surjective _⟩

theorem of_embedding (hXY : Representations.IsSubquotient X Y)
    {Z : Representations.{0} P} (j : Y ⟶ Z) (hj : Function.Injective (linearMap j)) :
    Representations.IsSubquotient X Z := by
  obtain ⟨N,i,q,hi,hq⟩ := hXY
  exact ⟨N,i ≫ j,q,hj.comp hi,hq⟩

theorem of_isos (hXY : Representations.IsSubquotient X Y)
    {Z W : Representations.{0} P} (e : X ≅ Z) (d : Y ≅ W) :
    Representations.IsSubquotient Z W := by
  obtain ⟨N,i,q,hi,hq⟩ := hXY
  exact ⟨N,i ≫ d.hom,q ≫ e.hom,(GK.injective d.hom).comp hi,
    (GK.surjective e.hom).comp hq⟩

theorem twist (hXY : Representations.IsSubquotient X Y) (χ : PairCharacter P) :
    Representations.IsSubquotient (pairCharacterTwist χ X) (pairCharacterTwist χ Y) := by
  obtain ⟨N,i,q,hi,hq⟩ := hXY
  exact ⟨pairCharacterTwist χ N,
    ofMap (linearMap (X := N) (Y := Y) i) ((pairCharacterTwist_intertwines_iff χ N Y _).mpr (morphism_intertwines i)),
    ofMap (linearMap (X := N) (Y := X) q) ((pairCharacterTwist_intertwines_iff χ N X _).mpr (morphism_intertwines q)),
    hi,hq⟩

end Representations.IsSubquotient

end ClassicalFPP
