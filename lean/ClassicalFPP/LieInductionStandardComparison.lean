import ClassicalFPP.RelativePairLieMap
import ClassicalFPP.LieInductionResolutionMap
import ClassicalFPP.LieInductionShapiroCycles

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hQder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : H),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (M : LieSubalgebra ℂ H) (L : GKCoordinates B M) [L.Presentation]
  (hM : (M.incl.toLinearMap.rTensor B).comp L.adjoint.coact = Q.adjoint.coact.comp M.incl.toLinearMap)
  (hMinc : M.incl.comp L.inclusion = Q.inclusion)
  (hL : Function.Surjective L.inclusion)
  (N : LieSubalgebra ℂ g) (L' : GKCoordinates B N) [L'.Presentation]
  (hN : (N.incl.toLinearMap.rTensor B).comp L'.adjoint.coact = P.adjoint.coact.comp N.incl.toLinearMap)
  (hNinc : N.incl.comp L'.inclusion = P.inclusion)
  (hL' : Function.Surjective L'.inclusion)
  (hMN : M.toSubmodule ≤ N.toSubmodule.comap H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (Z : Representations.{u} Q)

local notation "Ind" => lieInductionFunctor H P Q hP hi hinc hder
local notation "adj" => lieInductionAdjunction H P Q hP hi hinc hder
local notation "J" => relativePairProjectiveResolutionArbitrary
  M Q L hQ hM hB hMinc hQder hL Z l hl h₁
local notation "K" => relativePairProjectiveResolutionArbitrary
  N P L' hP hN hB hNinc hder hL' (Functor.obj (Ind) Z) l hl h₁
local notation "ψ" => relativePairLieCoefficientComplexMap Q P hQ hP
  M L hM hMinc hQder N L' hN hNinc hder hB H.incl hinc hi hMN
  Z (Functor.obj (Ind) Z)
  (NatTrans.app (Adjunction.unit (lieInductionAdjunction H P Q hP hi hinc hder)) Z)
local notation "σ" => ComplexShape.down ℕ

local instance : (Ind).Additive := (adj).left_adjoint_additive
local instance : (Ind).PreservesHomology := lieInduction_preservesHomology H P Q hP hi hinc hder
local instance : (Ind).PreservesProjectiveObjects := lieInduction_preservesProjectiveObjects H P Q hP hi hinc hder

local notation "IJ" => Functor.mapProjectiveResolution (Ind) (J)

/-- The canonical exterior comparison, extended by the actual coefficient
unit and induction adjunction, between the established standard resolutions. -/
def lieInductionStandardComparison : (IJ).complex ⟶ (K).complex :=
  lieInductionResolutionMap H P Q hP hi hinc hder (J).complex (K).complex (ψ)

local notation "φ" => lieInductionStandardComparison H P Q hP hi hinc hder hQ hQder
  M L hM hMinc hL N L' hN hNinc hL' hMN hB l hl h₁ Z

/-- This specific exterior comparison is an augmented lift of the identity
on the actual induced coefficient module. -/
theorem lieInductionStandardComparison_augmentation :
    (φ).f 0 ≫ (K).π.f 0 = (IJ).π.f 0 := by
  have hψ := relativePairLieCoefficientComplexMap_augmentation Q P hQ hP
    M L hM hMinc hQder N L' hN hNinc hder hB H.incl hinc hi hMN
    Z ((Ind).obj Z) ((adj).unit.app Z) hL hL' l hl h₁
  have he := lieInductionResolutionMap_augmentation H P Q hP hi hinc hder
    (J).complex (K).complex (ψ) ((J).π.f 0) ((K).π.f 0) hψ
  refine he.trans ?_
  symm
  change (Ind).map ((J).π.f 0) ≫
    ((HomologicalComplex.singleMapHomologicalComplex (Ind) (σ) 0).hom.app Z).f 0 = _
  simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv]
  exact (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
    (((Ind).map_comp _ _).symm.trans (congrArg (Ind).map (Category.comp_id _))))

private theorem inductionUnit_apply (z : Z.V) :
    linearMap ((adj).unit.app Z) z = compactLieInducedGenerator H Z.action z := by
  have he := (adj).homEquiv_id Z
  have hE : (adj).homEquiv Z ((Ind).obj Z) =
      lieInducedHomEquiv H P Q hP hi hinc hder Z ((Ind).obj Z) := by
    simp only [lieInductionAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rw [hE] at he
  exact (congrArg (fun f ↦ linearMap f z) he).symm

/-- The canonical lifted comparison retains the original inducing
coefficient on every standard pure tensor. -/
theorem lieInductionStandardComparison_generator (n : ℕ)
    (k : ((relativePairComplex M Q L hQ hM hB hMinc hQder).X n).V) (z : Z.V) :
    linearMap ((φ).f n)
        (compactLieInducedGenerator H ((J).complex.X n).action (k ⊗ₜ[ℂ] z)) =
      linearMap (relativePairLieMap Q P hQ hP M L hM hMinc hQder
        N L' hN hNinc hder hB H.incl hinc hi hMN n) k ⊗ₜ[ℂ]
        compactLieInducedGenerator H Z.action z := by
  calc
    _ = linearMap ((ψ).f n) (k ⊗ₜ[ℂ] z) :=
      lieInductionResolutionMap_generator H P Q hP hi hinc hder
        (J).complex (K).complex (ψ) n (k ⊗ₜ[ℂ] z)
    _ = _ := (relativePairLieCoefficientComplexMap_tmul Q P hQ hP
      M L hM hMinc hQder N L' hN hNinc hder hB H.incl hinc hi hMN
      Z ((Ind).obj Z) ((adj).unit.app Z) n k z).trans
        (congrArg (fun v ↦ linearMap (relativePairLieMap Q P hQ hP
          M L hM hMinc hQder N L' hN hNinc hder hB H.incl hinc hi hMN n) k ⊗ₜ[ℂ] v)
          (inductionUnit_apply H P Q hP hi hinc hder Z z))

variable [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} P)]

local notation "C₀" => coinvariantFunctor Q
local notation "C₁" => coinvariantFunctor P
local notation "CQJ" => Functor.obj (Functor.mapHomologicalComplex (C₀) (σ))
  (ProjectiveResolution.complex (J))
local notation "Rel" => compactPairRelativeChainComplex N P L' hP hN hB (Functor.obj (Ind) Z)
local notation "a" => lieInductionCoinvariantComplexIso H P Q hP hi hinc hder Z (J)
local notation "E" => relativePairTensorCoinvariantChainIso N P L' hP hN hB hNinc hder hL'
  (Functor.obj (Ind) Z)
local notation "DR" => lieInductionDerivedRelativeHomologyIso H P Q hP hi hinc hder Z
  N L' hN hNinc hL' hB l hl h₁

/-- The explicit canonical comparison into the actual compact relative complex. -/
def lieInductionStandardRelativeMap : (CQJ) ⟶ (Rel) :=
  ((a).hom ≫ ((C₁).mapHomologicalComplex (σ)).map (φ)) ≫ (E).inv

local notation "χ" => lieInductionStandardRelativeMap H P Q hP hi hinc hder hQ hQder
  M L hM hMinc hL N L' hN hNinc hL' hMN hB l hl h₁ Z

/-- This canonical comparison induces the existing derived Shapiro map. -/
theorem lieInductionStandardRelativeMap_homology (n : ℕ) :
    ((J).isoLeftDerivedObj (C₀) n).inv ≫ ((DR) n).hom =
      HomologicalComplex.homologyMap (χ) n :=
  lieInductionDerivedRelativeHomologyIso_homology_of_lift H P Q hP hi hinc hder Z (J)
    N L' hN hNinc hL' hB l hl h₁ (φ)
    (lieInductionStandardComparison_augmentation H P Q hP hi hinc hder hQ hQder
      M L hM hMinc hL N L' hN hNinc hL' hMN hB l hl h₁ Z) n

/-- Every prescribed cycle computes its actual Shapiro class through
the canonical exterior and coefficient-unit comparison. -/
theorem lieInductionStandardRelativeMap_apply_cycle (n : ℕ) (ξ : (CQJ).cycles n) :
    ((DR) n).hom (((J).isoLeftDerivedObj (C₀) n).inv ((CQJ).homologyπ n ξ)) =
      (Rel).homologyπ n (HomologicalComplex.cyclesMap (χ) n ξ) :=
  lieInductionDerivedRelativeHomologyIso_apply_cycle H P Q hP hi hinc hder Z (J)
    N L' hN hNinc hL' hB l hl h₁ (φ)
    (lieInductionStandardComparison_augmentation H P Q hP hi hinc hder hQ hQder
      M L hM hMinc hL N L' hN hNinc hL' hMN hB l hl h₁ Z) n ξ

/-- The canonical Shapiro representative sends an absolute exterior
generator to its actual exterior inclusion with the original inducing vector. -/
theorem lieInductionStandardRelativeMap_generator (n : ℕ) (w : ⋀[ℂ]^n H) (z : Z.V) :
    (χ).f n ((coinvariantRelations ((J).complex.X n)).mkQ
      (compactLieInducedGenerator M (relativeExteriorGKModule M Q L hQ hM hB hMinc hQder n).action
        (exteriorPower.map n M.toSubmodule.mkQ w) ⊗ₜ[ℂ] z)) =
      compactPairRelativeChainProjection N P L' hP hN hB ((Ind).obj Z) n
        (exteriorPower.map n H.incl.toLinearMap w ⊗ₜ[ℂ] compactLieInducedGenerator H Z.action z) := by
  let k : ((relativePairComplex M Q L hQ hM hB hMinc hQder).X n).V :=
    compactLieInducedGenerator M (relativeExteriorGKModule M Q L hQ hM hB hMinc hQder n).action
      (exteriorPower.map n M.toSubmodule.mkQ w)
  let v : ((J).complex.X n).V := k ⊗ₜ[ℂ] z
  let u := compactLieInducedGenerator H ((J).complex.X n).action v
  let q := (coinvariantRelations ((K).complex.X n)).mkQ
  let t := compactLieInducedGenerator H Z.action z
  let f := relativePairLieMap Q P hQ hP M L hM hMinc hQder
    N L' hN hNinc hder hB H.incl hinc hi hMN n
  let k' : ((relativePairComplex N P L' hP hN hB hNinc hder).X n).V :=
    compactLieInducedGenerator N (relativeExteriorGKModule N P L' hP hN hB hNinc hder n).action
      (exteriorPower.map n N.toSubmodule.mkQ (exteriorPower.map n H.incl.toLinearMap w))
  have ho := lieInductionCoinvariantComplexIso_generator H P Q hP hi hinc hder Z (J) n v
  have hc := coinvariantFunctor_map_mkQ ((φ).f n) u
  have hg := lieInductionStandardComparison_generator H P Q hP hi hinc hder hQ hQder
    M L hM hMinc hL N L' hN hNinc hL' hMN hB l hl h₁ Z n k z
  have hf : linearMap f k = k' := relativePairLieMap_generator Q P hQ hP
    M L hM hMinc hQder N L' hN hNinc hder hB H.incl hinc hi hMN n w
  calc
    _ = (E).inv.f n (((C₁).map ((φ).f n)).hom
        ((coinvariantRelations ((Ind).obj ((J).complex.X n))).mkQ u)) :=
      congrArg (fun x ↦ (E).inv.f n (((C₁).map ((φ).f n)).hom x)) ho
    _ = (E).inv.f n (q (linearMap ((φ).f n) u)) := congrArg (fun x ↦ (E).inv.f n x) hc
    _ = (E).inv.f n (q (linearMap f k ⊗ₜ[ℂ] t)) :=
      congrArg (fun x ↦ (E).inv.f n (q x)) hg
    _ = (E).inv.f n (q (k' ⊗ₜ[ℂ] t)) :=
      congrArg (fun x ↦ (E).inv.f n (q (x ⊗ₜ[ℂ] t))) hf
    _ = _ := relativePairTensorCoinvariantChainIso_inv_tmul N P L' hP hN hB hNinc hder hL'
      ((Ind).obj Z) n (exteriorPower.map n H.incl.toLinearMap w) t

end ClassicalFPP.RationalInduction
