import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleDeterminant
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.DiagonalLaurentWeights

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups
local notation "L₁" => DiagonalLaurentCoordinate (Fin 1)
variable {K J : Type} [Group K] [Group J] (G : ComplexAffineGroup K)
  (F : ComplexAffineGroup J) (q : K × ℂˣ →* J)
  (s : F.Coord →ₐc[ℂ] L₁)

/-- A rational action of a one-dimensional torus on an affine group
by right translations makes the coordinate algebra a sum of its weight
spaces. This applies to the entire algebra, including inverses of
invertible functions. -/
theorem adjoin_homogeneous
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      F.point (q (1,z 0)) b) :
    Algebra.adjoin ℂ {b | Homogeneous F q b} = ⊤ := by
  let c : TauCeti.Comodule ℂ F.Coord F.Coord := inferInstance
  let d := corestrictRationalComodule s.toCoalgHom c
  let S := Algebra.adjoin ℂ {b | Homogeneous F q b}
  have ht (β : Fin 1 → ℤ) (b : F.Coord)
      (hb : d.coact b = b ⊗ₜ[ℂ] diagonalLaurentMonomial β) :
      Homogeneous F q b := by
    refine ⟨β 0,fun j t ↦ ?_⟩
    let z : Fin 1 → ℂˣ := fun _ ↦ t
    let e := SectionFour.diagonalLaurentEvaluation 1 z
    have he : e.comp s.toAlgHom = F.point (q (1,t)) := AlgHom.ext (hs z)
    have h : atPoint (F.point (q (1,t))) c b = ((t ^ β 0 : ℂˣ) : ℂ) • b := by
      rw [← he,← SectionFour.pairCoordinate_corestrict_atPoint s c e b]
      change LinearMap.tensorComponent e.toLinearMap (d.coact b) = _
      rw [hb,LinearMap.tensorComponent_tmul]
      change SectionFour.diagonalLaurentEvaluation 1 z (diagonalLaurentMonomial β) • b = _
      rw [SectionFour.diagonalLaurentEvaluation_monomial,Fin.prod_univ_one]
    rw [F.point_mul]
    change F.point j (atPoint (F.point (q (1,t))) c b) = _
    rw [h,map_smul,smul_eq_mul]
  apply top_unique
  intro b _
  change b ∈ S.toSubmodule
  by_contra h
  have hn : S.toSubmodule.mkQ ≠ 0 := by
    intro he
    exact h ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun he b))
  obtain ⟨β,x,hx,he⟩ := diagonalLaurent_detects_weight d S.toSubmodule.mkQ hn
  exact hx ((Submodule.Quotient.mk_eq_zero _).mpr
    (show x ∈ S.toSubmodule from Algebra.subset_adjoin (ht β x he)))

end ABPTV.ScalarCircle
end ClassicalFPP
