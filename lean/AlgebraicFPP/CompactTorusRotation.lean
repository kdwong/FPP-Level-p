import AlgebraicFPP.CompactCentralPoint
import AlgebraicFPP.CompactTorusLattice

/-! Realization of the Cartan involution on a union of rotation
planes. The proof applies to rational compact actions and hence
also to the compact groups of the residual principal series. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 3000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

variable {A g I : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {B : Basis I ℂ D.h}

def simultaneousRotation (S : Finset I) (z : ℂ) (hz : z ≠ 0) :
    DiagonalLaurentCoordinate I →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (I → ℤ)
    { toFun := fun β ↦ z ^ (∑ i ∈ S, β.toAdd i)
      map_one' := by change z ^ (∑ _i ∈ S, (0 : ℤ)) = 1; simp
      map_mul' := fun α β ↦ by
        change z ^ (∑ i ∈ S, (α.toAdd i + β.toAdd i)) = _
        rw [Finset.sum_add_distrib,zpow_add₀ hz] }

theorem simultaneousRotation_monomial (S : Finset I) (z : ℂ) (hz : z ≠ 0) (β : I → ℤ) :
    simultaneousRotation S z hz (diagonalLaurentMonomial β) = z ^ (∑ i ∈ S, β i) := by
  simp [simultaneousRotation,AddMonoidAlgebra.lift_single]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "T" => DiagonalLaurentCoordinate I

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] {d : ℂ} (R : CompactTorusMap D B d)

private theorem adjoint_weight {x : 𝔤} {β : I → ℤ}
    (hx : (corestrictRationalComodule R.restrict.toCoalgHom P.adjoint).coact x =
      x ⊗ₜ[ℂ] diagonalLaurentMonomial β) (i : I) :
    d • ⁅((B i : P.k) : 𝔤),x⁆ = (β i : ℂ) • x := by
  let _ := P.adjoint
  let C := corestrictRationalComodule R.restrict.toCoalgHom P.adjoint
  have h : LinearMap.tensorComponent (diagonalLaurentExponent i) (C.coact x) =
      (β i : ℂ) • x := by
    rw [show C.coact x = _ from hx,LinearMap.tensorComponent_tmul,
      diagonalLaurentExponent_monomial]
  change LinearMap.tensorComponent (diagonalLaurentExponent i)
    (TensorProduct.map LinearMap.id R.restrict.toCoalgHom.toLinearMap (P.adjoint.coact x)) = _ at h
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← diagonalLaurentTangent_functional,
    ← coordinateTangentMap_functional] at h
  change lieAction _ (coordinateTangentMap R.restrict (diagonalLaurentTangent i)) x = _ at h
  rw [R.tangent, map_smul, LinearMap.smul_apply] at h
  refine Eq.trans (congrArg (d • ·) ?_) h
  exact ((P.adjoint_differential (P.compactTangentEquiv (B i)) x).trans
    (congrArg (fun y : 𝔤 ↦ ⁅y,x⁆) (P.compactTangentEquiv_inclusion (B i)))).symm

include R in
/-- It suffices to check the sign of the involution on the
eigenspaces for the sum of the chosen plane generators. -/
theorem inner_of_rotations [P.pairCoordinates.Presentation] (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ e : ℂ ⊗[ℝ] A, e * e = e → e = 0 ∨ e = 1)
    (S : Finset I) (z : ℂ) (hz : z ≠ 0)
    (hs : ∀ (n : ℤ) (x : 𝔤),
        d • ⁅(((∑ i ∈ S, B i : D.h) : P.k) : 𝔤),x⁆ = (n : ℂ) • x →
        z ^ n • x = complexificationLieEquiv P.theta x) :
    Inner P := by
  let q := simultaneousRotation S z hz
  let p := q.comp R.restrict.toAlgHom
  refine inner_of_adjoint hB hc (toConv p) ?_
  let C := corestrictRationalComodule R.restrict.toCoalgHom P.adjoint
  suffices he : atPoint p P.adjoint - (complexificationLieEquiv P.theta).toLinearMap = 0 by
    exact fun x ↦ sub_eq_zero.mp (LinearMap.congr_fun he x)
  by_contra h
  obtain ⟨β,x,hx,hw⟩ := diagonalLaurent_detects_weight C _ h
  have ha : atPoint p P.adjoint x = z ^ (∑ i ∈ S, β i) • x := by
    have he : atPoint p P.adjoint x = LinearMap.tensorComponent q.toLinearMap (C.coact x) := by
      change _ = LinearMap.tensorComponent q.toLinearMap
        (TensorProduct.map LinearMap.id R.restrict.toCoalgHom.toLinearMap (P.adjoint.coact x))
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
      rfl
    rw [he,hw,LinearMap.tensorComponent_tmul]
    exact congrArg (· • x) (simultaneousRotation_monomial S z hz β)
  apply hx
  apply sub_eq_zero.mpr
  refine ha.trans (hs _ x ?_)
  change d • ⁅P.k.incl (D.h.incl (∑ i ∈ S, B i)),x⁆ = _
  rw [map_sum,map_sum,sum_lie,Finset.smul_sum,Int.cast_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ adjoint_weight R hw i

end ClassicalFPP.SectionSeven
