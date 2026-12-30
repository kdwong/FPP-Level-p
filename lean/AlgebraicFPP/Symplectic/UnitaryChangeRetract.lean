import AlgebraicFPP.Symplectic.UnitaryChangeLowest
import AlgebraicFPP.Symplectic.JointCommutant
import AlgebraicFPP.Symplectic.CoordinateRestriction

/-! Direct summands and generating endomorphisms of the tempered
induction in either system of coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm

open SectionFour

local notation "L₀" => C.matrixCover D
local notation "χ₀" => PairCharacter.trivialOn Q
local notation "T₀" => F.onCover (L₀) (χ₀)
local notation "M₀" => D.matrixCover C
open CategoryTheory

open Representations
local notation "E₀" => (C.identifies D).equivalence RQ.separates

def change_inclusion {X : Representations.{0} P} {Y : Representations.{0} Q}
    (i : (M₀).pull Y ⟶ X) : Y ⟶ (L₀).pull X := by
  let u := linearMap i
  exact ofMap u (((C.identifies D).reverse_restriction RQ.separates (C.identifies D)
    RP.separates LieHom.id LieHom.id (fun _ ↦ rfl) Y X u).mpr
      (morphism_intertwines i))

def change_projection {X : Representations.{0} P} {Y : Representations.{0} Q}
    (r : X ⟶ (M₀).pull Y) : (L₀).pull X ⟶ Y := by
  let u := linearMap r
  exact ofMap u (((D.identifies C).reverse_restriction RP.separates (D.identifies C)
    RQ.separates LieHom.id LieHom.id (fun _ ↦ rfl) X Y u).mp
      (morphism_intertwines r))

theorem change_retract {X : Representations.{0} P} {Y : Representations.{0} Q}
    {i : (M₀).pull Y ⟶ X} {r : X ⟶ (M₀).pull Y} (he : i ≫ r = 𝟙 ((M₀).pull Y)) :
    C.change_inclusion D i ≫ C.change_projection D r = 𝟙 Y := by
  have h := congrArg linearMap he
  exact Representations.hom_ext h

theorem change_commutant {I : Type} {X : Representations.{0} P} (T : I → (X ⟶ X))
    (ht : GeneratesCommutant T) :
    GeneratesCommutant (fun k ↦ (E₀).functor.map (T k)) := by
  intro a
  obtain ⟨b,rfl⟩ := (E₀).functor.map_surjective a
  exact ht b

theorem changed_isotypic (X : Representations.{0} P) (w : UnitaryWeight p q)
    (hw : w.IsDominantIntegral) :
    ((T₀).compactType w hw).isotypic ((L₀).pull X).coaction =
      (F.compactType w hw).isotypic X.coaction := by
  rw [C.changed_types D,(L₀).pull_coaction]
  exact compactType_isotypic_corestrict_eq (φ).toBialgHom.toCoalgHom (φ).injective
    (F.compactType w hw) X.coaction

theorem changed_once (X : Representations.{0} P) (w : UnitaryWeight p q)
    (hw : w.IsDominantIntegral) (hm : (F.compactType w hw).OccursOnce X.coaction) :
    ((T₀).compactType w hw).OccursOnce ((L₀).pull X).coaction := by
  rw [C.changed_types D,(L₀).pull_coaction]
  exact (corestrictHomEquiv_of_injective (φ).toBialgHom.toCoalgHom (φ).injective
    (F.compactType w hw).action X.coaction).finrank_eq.symm.trans hm

end ClassicalFPP.UnitaryMatrixCoordinates
