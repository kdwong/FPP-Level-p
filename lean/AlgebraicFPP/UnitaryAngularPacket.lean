import AlgebraicFPP.UnitarySimpleAngularIso
import AlgebraicFPP.UnitaryAngularWalls

/-! Classification of the simple angular constituents in a fixed Levi. -/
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

variable {X Y Z W : Representations.{0} Q.leviPair}

variable {b b' : Fin d.length → Bool}

/-- The angular constituent can be selected for every orientation
in the same principal series. -/
theorem exists_angular_member (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z)
    (s : Fin d.length → Bool) :
    ∃ X : Representations.{0} Q.leviPair, X.IsIrreducible ∧
      Representations.IsSubquotient X Z ∧ (Q.withOrientations s).HasAngularLine 0 X.action := by
  let T := Q.withOrientations s
  obtain ⟨_,J,hJ,hq,ha⟩ := T.principal_angular_constituent (d.orient_valid hd s) Z
    (Q.principal_withOrientations s Z hZ)
  have h := (ha 0).1
  rw [T.translated_zero] at h
  refine ⟨J.obj,(ABPTV.inCoordinates_simple T.leviPairPresentation J).mp hJ,?_,h⟩
  obtain ⟨S,i,q,hi,hq'⟩ := hq
  exact ⟨S,i,q,GK.injective i,GK.surjective q⟩

/-- The simple modules of the inducing Levi selected by the angular
characters are isomorphic exactly when their orientations agree at each
parallelogram having at least one zero exponent. -/
theorem angular_member_iso_iff (hd : d.IsValid)
    (hZ : Q.IsPrincipalSeries Z) (hW : Q.IsPrincipalSeries W)
    (hx : X.IsIrreducible) (hy : Y.IsIrreducible)
    (hX : Representations.IsSubquotient X Z) (hY : Representations.IsSubquotient Y W)
    (ha : (Q.withOrientations b).HasAngularLine 0 X.action)
    (hb : (Q.withOrientations b').HasAngularLine 0 Y.action) :
    Nonempty (X ≅ Y) ↔ ∀ k : d.Wall, b k.val = b' k.val := by
  rw [← Q.angular_orientation_iff hd hZ hx hX ha]
  constructor
  · rintro ⟨e⟩
    obtain ⟨y,hy₀,hy'⟩ := (Q.angular_vector_iff b' Y.action).mp hb
    have h : Y.CompactEigen (fun x ↦ (d.orient b').angularTrace 0 (C.lie x.val)) y := hy'
    exact (Q.angular_vector_iff b' X.action).mpr
      ⟨linearMap e.inv y,fun he ↦ hy₀ (GK.injective e.inv (he.trans (map_zero _).symm)),
        h.map e.inv⟩
  intro h
  exact (Q.withOrientations b').simple_angular_iso
    (Q.principal_withOrientations b' Z hZ) (Q.principal_withOrientations b' W hW)
    hx hy hX hY h hb

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
