import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagIndependent
import AlgebraicFPP.SignaturePlaneAction

/-! The actions of elementary skew matrices in arbitrary defining bases. -/



noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 295000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups


variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [R : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {c n : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) n c)



open CompactFactor Variation

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {u : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {v : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W}
  {x : Basis (Fin n) ℂ V} {y : Basis (Fin c) ℂ W}
  (hu : MatrixOn u x (largeMatrix P f)) (hv : MatrixOn v y (smallMatrix P f))
local notation "D" => signaturePlane P hθ f

theorem MatrixOn.plane_generator
    {X : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A) → Matrix (Fin n) (Fin n) ℂ}
    (h : MatrixOn u x X) {t} {i j : Fin n} (he : X t = skewUnit i j) (z : V) :
    x.equivFun (infinitesimal u t z) = definingGenerator i j (x.equivFun z) := by
  suffices ha : x.equivFun.toLinearMap.comp (infinitesimal u t) =
      (definingGenerator i j).comp x.equivFun.toLinearMap from LinearMap.congr_fun ha z
  apply x.ext
  intro k
  have hb (l : Fin n) : x.equivFun (x l) = Pi.basisFun ℂ _ l := by
    ext m
    simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]
  change x.equivFun (infinitesimal u t (x k)) = definingGenerator i j (x.equivFun (x k))
  rw [h.unit he,hb,definingGenerator_basis,map_sub]
  simp [apply_ite x.equivFun, hb,eq_comm]

include hu hv in
theorem transported_pair (p : SpinPlanes n c) (z : V) (w : W) :
    x.equivFun (infinitesimal u ((D) p) z) ⊗ₜ[ℂ] y.equivFun w +
      x.equivFun z ⊗ₜ[ℂ] y.equivFun (infinitesimal v ((D) p) w) =
        vectorPairGenerator n c p (x.equivFun z ⊗ₜ[ℂ] y.equivFun w) := by
  rw [vectorPairGenerator,pairGenerator_tmul]
  rcases p with ⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩
  · obtain ⟨h₁,h₂⟩ := large_plane P hθ f i j h
    rw [hu.plane_generator h₁, hv.vanishes h₂, map_zero]
    rfl
  obtain ⟨h₁,h₂⟩ := small_plane P hθ f i j h
  rw [hv.plane_generator h₁,hu.vanishes h₂,map_zero]
  rfl

#print axioms transported_pair
end RowRotation
end ClassicalFPP.OrdinaryGrading
