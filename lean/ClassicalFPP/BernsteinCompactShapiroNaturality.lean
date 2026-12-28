import ClassicalFPP.BernsteinCompactShapiro
import ClassicalFPP.InductionTensorNaturality

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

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
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (hfull : Function.Surjective P.inclusion) (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] [EnoughProjectives (Representations.{u} Q)]

local instance : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "BI" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DB" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "Tᵛ" => finiteDualModule hB (restrictCompact r T)
local notation "G" => tensorRight (Tᵛ) hB
set_option hygiene false in
local notation "F" => (linearCoyoneda ℂ (Representations.{u} P)).obj (Opposite.op T)
local notation "CQ" => coinvariantFunctor Q
local notation:max "A" X:arg J:arg n:arg => bernsteinCompactHomIsoDerivedCoinvariant D hD hDfin S hS hSfin
  r hP hQ hC hB hfull i₀ h₀ T X J n

/-- The Bernstein multiplicity comparison with derived coinvariants
is natural for every coefficient morphism. -/
theorem bernsteinCompactHomIsoDerivedCoinvariant_naturality
    {X Y : Representations.{u} Q} (p : X ⟶ Y) (J : ProjectiveResolution X)
    (J' : ProjectiveResolution Y) (n : ℕ) :
    (F).map ((DB n).map p) ≫ (A Y J' n).hom =
      (A X J n).hom ≫ ((CQ).leftDerived n).map ((G).map p) := by
  letI : (G).PreservesProjectiveObjects := tensorRight_preservesProjectiveObjects hB (Tᵛ)
  let φ : ProjectiveResolution.Hom J J' p :=
    ⟨ProjectiveResolution.lift p J J', HomologicalComplex.congr_hom
      (ProjectiveResolution.lift_commutes p J J') 0⟩
  let ψ := LeftDerived.mapResolutionHom (G) p J J' φ
  let J₁ := (G).mapProjectiveResolution J
  let J₂ := (G).mapProjectiveResolution J'
  let E := bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
  let E₁ := (Functor.mapHomologicalComplexCompIso E (.down ℕ)).app J.complex
  let E₂ := (Functor.mapHomologicalComplexCompIso E (.down ℕ)).app J'.complex
  let F₀ := tensorRight (finiteDualModule hC T) hC ⋙ coinvariantFunctor P
  let a := ((F₀).mapHomologicalComplex (.down ℕ)).map
    (((BI).mapHomologicalComplex (.down ℕ)).map φ.hom)
  let b := ((CQ).mapHomologicalComplex (.down ℕ)).map ψ.hom
  let C₁ := bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
    hC hfull i₀ h₀ T X J n
  let C₂ := bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
    hC hfull i₀ h₀ T Y J' n
  have h₁ : (F).map ((DB n).map p) ≫ C₂.hom = C₁.hom ≫
      HomologicalComplex.homologyMap a n :=
    bernsteinCompactHomIsoCoinvariantHomology_naturality D hD hDfin S hS hSfin
      r hP hQ hC hfull i₀ h₀ T p J J' φ n
  have h₂ : HomologicalComplex.homologyMap a n ≫ HomologicalComplex.homologyMap E₂.hom n =
      HomologicalComplex.homologyMap E₁.hom n ≫ HomologicalComplex.homologyMap b n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
      ((Functor.mapHomologicalComplexCompIso E (.down ℕ)).hom.naturality φ.hom)
  have hψ : ψ.hom.f 0 ≫ J₂.π.f 0 = J₁.π.f 0 ≫ (G).map p :=
    ψ.hom_f_zero_comp_π_f_zero.trans
      (congrArg (J₁.π.f 0 ≫ ·) (ChainComplex.single₀_map_f_zero ((G).map p)))
  have h₃ : HomologicalComplex.homologyMap b n ≫ (J₂.isoLeftDerivedObj (CQ) n).inv =
      (J₁.isoLeftDerivedObj (CQ) n).inv ≫ ((CQ).leftDerived n).map ((G).map p) :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality ((G).map p)
      J₁ J₂ ψ.hom hψ (CQ) n).symm
  exact ((CommSq.mk h₁).vert_comp ((CommSq.mk h₂).vert_comp (CommSq.mk h₃))).w

variable (H : LieSubalgebra ℂ g) (R : GKCoordinates B H) [R.Presentation]
  (hi : (H.incl.toLinearMap.rTensor B).comp R.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp R.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  [EnoughProjectives (Representations.{u} R)]

local notation "I" => lieInductionFunctor H Q R hQ hi hinc hder
local notation "Res" => restrictLieFunctor H.incl hinc hi
local notation "F₀" => tensorRight ((Res).obj (Tᵛ)) hB
local notation "CR" => coinvariantFunctor R
local notation:max "B" X:arg n:arg => bernsteinCompactHomIsoInducedDerivedCoinvariant D hD hDfin S hS hSfin
  r hP hQ hC hB hfull i₀ h₀ T H R hi hinc hder X n

/-- The compact Shapiro comparison is natural for an arbitrary morphism
of inducing coefficients, including a projected enveloping operator. -/
theorem bernsteinCompactHomIsoInducedDerivedCoinvariant_naturality
    {X Y : Representations.{u} R} (p : X ⟶ Y) (n : ℕ) :
    (F).map ((DB n).map ((I).map p)) ≫ (B Y n).hom =
      (B X n).hom ≫ ((CR).leftDerived n).map ((F₀).map p) := by
  let J := ProjectiveResolution.of ((I).obj X)
  let J' := ProjectiveResolution.of ((I).obj Y)
  let t := pairInducedTensorIso H Q R hQ hi hinc hder hB X (Tᵛ)
  let t' := pairInducedTensorIso H Q R hQ hi hinc hder hB Y (Tᵛ)
  let s := lieInductionDerivedCoinvariantIso H Q R hQ hi hinc hder n
  have h₁ := bernsteinCompactHomIsoDerivedCoinvariant_naturality
    D hD hDfin S hS hSfin r hP hQ hC hB hfull i₀ h₀ T ((I).map p) J J' n
  have h₂' := pairInducedTensorIso_naturality_left H Q R hQ hi hinc hder hB (Tᵛ) p
  have h₂ : (G).map ((I).map p) ≫ t'.inv = t.inv ≫ (I).map ((F₀).map p) := by
    apply (cancel_mono t'.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h₂', Iso.inv_hom_id_assoc]
  have h₂'' := congrArg ((CQ).leftDerived n).map h₂
  simp only [Functor.map_comp] at h₂''
  have h₃ := s.inv.naturality ((F₀).map p)
  exact ((CommSq.mk h₁).vert_comp ((CommSq.mk h₂'').vert_comp (CommSq.mk h₃))).w

end ClassicalFPP.PairHecke
