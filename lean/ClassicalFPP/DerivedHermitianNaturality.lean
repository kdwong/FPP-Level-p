import ClassicalFPP.CompletedRestrictionDualIso
import ClassicalFPP.HermitianDualComplexNaturality

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke

open Representations

universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  [EnoughProjectives (Representations.{u} Q)]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (lC : WithConv (C →ₗ[ℂ] ℂ)) (hlC : IsLeftIntegral lC) (h₁C : lC (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "H" => restrictedHermitianDualFunctor γP hC hP
local notation "L" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor restrictedHermitianDualFunctor

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived Hermitian comparison commutes with coefficient morphisms
computed on arbitrary projective resolutions. -/
theorem derivedHermitianComparison_naturality (η : (Ind).op ⋙ H ≅ L ⋙ Γ)
    {X Y : Representations.{u} Q} (f : X ⟶ Y) (J : ProjectiveResolution X)
    (K : ProjectiveResolution Y) (φ : ProjectiveResolution.Hom J K f) (n : ℕ) :
    (H).map ((DInd n).map f).op ≫
      (derivedHermitianComparison_of_natIso D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
        lC hlC h₁C lB hlB h₁B η X J n).hom =
    (derivedHermitianComparison_of_natIso D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
      lC hlC h₁C lB hlB h₁B η Y K n).hom ≫ (RΓ n).map ((L).map f.op) := by
  let _ := enoughInjectives hQ
  let A := (Ind).mapHomologicalComplex (.down ℕ)
  let p := A.map φ.hom
  let q := (HomologicalComplex.opFunctor (Representations.{u} Q) (.down ℕ)).map φ.hom.op
  let Jd := restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X J
  let Kd := restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B Y K
  let ψ : Kd.cocomplex ⟶ Jd.cocomplex := ((L).mapHomologicalComplex (.up ℕ)).map q
  let E := NatIso.mapHomologicalComplex η (.up ℕ)
  let a := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X J n
  let b := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ Y K n
  have hφ : φ.hom.f 0 ≫ K.π.f 0 = J.π.f 0 ≫ f :=
    φ.hom_f_zero_comp_π_f_zero.trans (by rw [ChainComplex.single₀_map_f_zero])
  have hleft : ((DInd n).map f).op ≫ a.inv.op =
      b.inv.op ≫ (HomologicalComplex.homologyMap p n).op :=
    congrArg Quiver.Hom.op
      (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f J K φ.hom hφ (Ind) n)
  have hleft' : (H).map ((DInd n).map f).op ≫ (H).map a.inv.op =
      (H).map b.inv.op ≫ (H).map (HomologicalComplex.homologyMap p n).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, hleft]
  have hright : Kd.ι.f 0 ≫ ψ.f 0 = (L).map f.op ≫ Jd.ι.f 0 := by
    dsimp only [Kd, Jd]
    rw [restrictedHermitianDual_injectiveResolution_ι_zero,
      restrictedHermitianDual_injectiveResolution_ι_zero]
    change (L).map (K.π.f 0).op ≫ (L).map (φ.hom.f 0).op =
      (L).map f.op ≫ (L).map (J.π.f 0).op
    simp only [← Functor.map_comp, ← op_comp, hφ]
  have hmid := congrArg (fun v ↦ HomologicalComplex.homologyMap v n) (E.hom.naturality q)
  simp only [HomologicalComplex.homologyMap_comp] at hmid
  let pH := ((H).mapHomologicalComplex (.up ℕ)).map
    ((HomologicalComplex.opFunctor (Representations.{u} P) (.down ℕ)).map p.op)
  let pΓ := ((Γ).mapHomologicalComplex (.up ℕ)).map ψ
  change HomologicalComplex.homologyMap pH n ≫ HomologicalComplex.homologyMap (E.hom.app J.complex.op) n =
    HomologicalComplex.homologyMap (E.hom.app K.complex.op) n ≫ HomologicalComplex.homologyMap pΓ n at hmid
  let dualHomology (W : ChainComplex (Representations.{u} P) ℕ) :=
    (restrictedHermitianDual_homologyIso γP hC hP lC hlC h₁C W n).hom
  have hhom : (H).map (HomologicalComplex.homologyMap p n).op ≫ dualHomology (A.obj J.complex) =
    dualHomology (A.obj K.complex) ≫ HomologicalComplex.homologyMap pH n :=
    restrictedHermitianDual_homologyIso_naturality γP hC hP lC hlC h₁C p n
  have hlast : HomologicalComplex.homologyMap pΓ n ≫ (Jd.isoRightDerivedObj (Γ) n).inv =
    (Kd.isoRightDerivedObj (Γ) n).inv ≫ (RΓ n).map ((L).map f.op) :=
    (InjectiveResolution.isoRightDerivedObj_inv_naturality
      ((L).map f.op) Kd Jd ψ hright (Γ) n).symm
  change (H).map ((DInd n).map f).op ≫
    ((H).map a.inv.op ≫ dualHomology (A.obj J.complex) ≫
      HomologicalComplex.homologyMap (E.hom.app J.complex.op) n ≫ (Jd.isoRightDerivedObj (Γ) n).inv) =
    ((H).map b.inv.op ≫ dualHomology (A.obj K.complex) ≫
      HomologicalComplex.homologyMap (E.hom.app K.complex.op) n ≫ (Kd.isoRightDerivedObj (Γ) n).inv) ≫
    (RΓ n).map ((L).map f.op)
  let a₁ := CommSq.mk hleft'.symm
  let a₂ := CommSq.mk hhom.symm
  let a₃ := CommSq.mk hmid.symm
  let a₄ := CommSq.mk hlast.symm
  exact (a₁.horiz_comp (a₂.horiz_comp (a₃.horiz_comp a₄))).w.symm

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- Hermitian duality exchanges the two derived functors naturally in the coefficient. -/
def derivedHermitianComparisonNatIso (η : (Ind).op ⋙ H ≅ L ⋙ Γ) (n : ℕ) :
    (DInd n).op ⋙ H ≅ L ⋙ RΓ n := by
  let component (X : Representations.{u} Q) :=
    derivedHermitianComparison_of_natIso D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
      lC hlC h₁C lB hlB h₁B η X (ProjectiveResolution.of X) n
  refine NatIso.ofComponents (fun X ↦ component X.unop) ?_
  intro X Y f
  let J := ProjectiveResolution.of Y.unop
  let K := ProjectiveResolution.of X.unop
  let φ : ProjectiveResolution.Hom J K f.unop :=
    ⟨ProjectiveResolution.lift f.unop J K, ProjectiveResolution.lift_commutes_zero f.unop J K⟩
  exact derivedHermitianComparison_naturality D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
    lC hlC h₁C lB hlB h₁B η f.unop J K φ n

set_option maxHeartbeats 650000 in
/-- The natural derived comparison may be evaluated on any projective resolution. -/
theorem derivedHermitianComparisonNatIso_hom_app_resolution
    (η : (Ind).op ⋙ H ≅ L ⋙ Γ) (X : Representations.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    (derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
      lC hlC h₁C lB hlB h₁B η n).hom.app (op X) =
    (derivedHermitianComparison_of_natIso D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
      lC hlC h₁C lB hlB h₁B η X J n).hom := by
  let K := ProjectiveResolution.of X
  let φ : ProjectiveResolution.Hom J K (𝟙 X) :=
    ⟨ProjectiveResolution.lift (𝟙 X) J K, ProjectiveResolution.lift_commutes_zero (𝟙 X) J K⟩
  have h := derivedHermitianComparison_naturality D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
    lC hlC h₁C lB hlB h₁B η (𝟙 X) J K φ n
  have hl : (H).map ((DInd n).map (𝟙 X)).op = 𝟙 _ :=
    (congrArg (fun f : (DInd n).obj X ⟶ (DInd n).obj X ↦ (H).map f.op)
      ((DInd n).map_id X)).trans ((H).map_id (op ((DInd n).obj X)))
  have hr : (RΓ n).map ((L).map (𝟙 X).op) = 𝟙 _ :=
    (congrArg (RΓ n).map ((L).map_id (op X))).trans ((RΓ n).map_id ((L).obj (op X)))
  rw [hl, hr, Category.id_comp, Category.comp_id] at h
  exact h.symm

set_option maxHeartbeats 950000 in
/-- The canonical algebraic Bernstein–Zuckerman Hermitian duality is
natural in the coefficient. -/
def bernsteinDerivedHermitianDualNatIso
    (hLie : ∀ x, γP.lie x = γQ.lie x)
    (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
    (n : ℕ) : (DInd n).op ⋙ H ≅ L ⋙ RΓ n :=
  derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
    lC hlC h₁C lB hlB h₁B
    (hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
      (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
      (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)) n

/-- The morphism to the Hermitian dual obtained from the left–right comparison
and derived Hermitian duality. -/
def bernsteinDerivedFormMap {n : ℕ}
    (e : DInd n ≅ RΓ n) (d : (DInd n).op ⋙ H ≅ L ⋙ RΓ n)
    {X : Representations.{u} Q} (b : X ⟶ (L).obj (op X)) :
    (DInd n).obj X ⟶ (H).obj (op ((DInd n).obj X)) :=
  e.hom.app X ≫ (RΓ n).map b ≫ (d.app (op X)).inv

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Applying the derived comparison to a pulled-back pairing agrees with
pulling back the pairing after derived induction. -/
theorem bernsteinDerivedFormMap_pullback {n : ℕ}
    (e : DInd n ≅ RΓ n) (d : (DInd n).op ⋙ H ≅ L ⋙ RΓ n)
    {X Y : Representations.{u} Q} (f : X ⟶ Y) (b : Y ⟶ (L).obj (op Y)) :
    (DInd n).map f ≫
      bernsteinDerivedFormMap D hD hDfin S hS hSfin r hP hQ γP hC γQ hB e d b ≫
        (H).map ((DInd n).map f).op =
    bernsteinDerivedFormMap D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
      e d (f ≫ b ≫ (L).map f.op) := by
  have he := e.hom.naturality f
  have hd := d.inv.naturality f.op
  change (RΓ n).map ((L).map f.op) ≫ (d.app (op X)).inv =
    (d.app (op Y)).inv ≫ (H).map ((DInd n).map f).op at hd
  simp only [bernsteinDerivedFormMap, Functor.map_comp, Category.assoc]
  rw [(reassoc_of% he), ← hd]

end ClassicalFPP.PairHecke
