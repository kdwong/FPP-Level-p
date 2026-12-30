import AlgebraicFPP.Inflation
import AlgebraicFPP.MatchedParabolics

/-! Pullback on complex points of a real central cover. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV.Inflation
open SectionTen RationalComodule
set_option maxHeartbeats 1300000

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))

/-- The homomorphism of Harish–Chandra pairs defined by the covering. -/
def compact (P : CartanPair A g) :
    (ambient (p.upstairs P) hb).CompactMap (ambient P ha) where
  hom := pointPullback p.pullℂ
  coordinate := p.pullℂ
  pullback _ := rfl
  tangent := p.tangent.toLieHom
  embedding := rfl
  differential := p.differential
  adjoint k := by
    apply LinearMap.ext
    intro x
    let _ := P.adjoint
    change LinearMap.tensorComponent k.ofConv.toLinearMap
        (p.pullℂ.toCoalgHom.toLinearMap.lTensor _ (P.adjoint.coact x)) =
      LinearMap.tensorComponent (k.ofConv.comp p.pullℂ.toAlgHom).toLinearMap (P.adjoint.coact x)
    rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl

local notation "R" => ambientPresentation P ha
local notation "S" => ambientPresentation (p.upstairs P) hb

/-- Evaluation of the inflated coaction is restriction along the point map. -/
def restrictIso (X : HC.{0} (ambient P ha)) :
    (p.inflate R S X).obj ≅ (p.compact ha hb P).restrict.obj X.obj :=
  GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.obj.V) (by
    intro k v
    letI := R
    letI := S
    let Z : Representations.{0} P.pairCoordinates := X.obj
    let d := corestrictRationalComodule p.pullℂ.toCoalgHom Z.coaction
    refine ((S).action_apply d k v).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (DFunLike.congr_fun
      Z.action_coaction
        ((p.compact ha hb P).hom k)) v)
    refine Eq.trans ?_ ((R).action_apply Z.coaction ((p.compact ha hb P).hom k) v).symm
    change LinearMap.tensorComponent k.ofConv.toLinearMap
        (p.pullℂ.toCoalgHom.toLinearMap.lTensor _ (Z.coact v)) =
      LinearMap.tensorComponent (k.ofConv.comp p.pullℂ.toAlgHom).toLinearMap (Z.coact v)
    rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl) (fun _ _ ↦ rfl)

/-- Descent of the first-level conclusion, with a prescribed parameter and form. -/
theorem descend (h : ParabolicCorrespondence (p.compact ha hb P))
    (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g))
    (hu : FirstLevelAssertion hb (p.weights D) C) :
    FirstLevelAssertion ha D C := by
  intro X H Λ hs hH hχ hn hout
  let Y := p.inflate R S X
  have hn' : ¬ HasProperWeaklyGood hb Y :=
    mt (weaklyGood_cover _ h X Y (p.restrictIso ha hb X)).mp hn
  exact (p.indefinite_iff R S X D H).mp
    (hu Y H Λ ((p.simple R S X).mpr hs) (p.jointForm R S X H hH) hχ hn' hout)

end ClassicalFPP.ABPTV.Inflation
