import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagTensorRetraction
import AlgebraicFPP.IntegralFlagGenerators

/-! Intertwining for the rectangular summand of the orthogonal Lie algebra. -/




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


def insertion (x : Basis (Fin n) ℂ V) (y : Basis (Fin c) ℂ W) :
    V ⊗[ℂ] W →ₗ[ℂ] G :=
  P.p.subtype.comp ((signatureRealTensor P hθ f.rectangle).toLinearMap.comp
    (TensorProduct.congr x.equivFun y.equivFun).toLinearMap)

theorem insertion_injective : Function.Injective (insertion P hθ f x y) :=
  Subtype.val_injective.comp ((signatureRealTensor P hθ f.rectangle).injective.comp
    (TensorProduct.congr x.equivFun y.equivFun).injective)

theorem insertion_apply (z : V) (w : W) :
    insertion P hθ f x y (z ⊗ₜ[ℂ] w) =
      (signatureRealTensor P hθ f.rectangle (x.equivFun z ⊗ₜ[ℂ] y.equivFun w)).val := rfl

include hu hv in
theorem insertion_plane (p : SpinPlanes n c) (z : V) (w : W) :
    infinitesimal P.adjoint ((D) p) (insertion P hθ f x y (z ⊗ₜ[ℂ] w)) =
    insertion P hθ f x y (infinitesimal u ((D) p) z ⊗ₜ[ℂ] w +
        z ⊗ₜ[ℂ] infinitesimal v ((D) p) w) := by
  rw [show ∀ g, infinitesimal P.adjoint ((D) p) g = ⁅P.inclusion ((D) p),g⁆
    from P.adjoint_differential _, insertion_apply,← signatureFrame_lie,
    ← transported_pair P hθ f hu hv]
  simp only [map_add,insertion_apply,Submodule.coe_add]

include hu hv in
theorem insertion_lie (t : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (z : V) (w : W) :
    infinitesimal P.adjoint t (insertion P hθ f x y (z ⊗ₜ[ℂ] w)) =
    insertion P hθ f x y (infinitesimal u t z ⊗ₜ[ℂ] w + z ⊗ₜ[ℂ] infinitesimal v t w) := by
  have hm : t ∈ Submodule.span ℂ (Set.range (D)) := by
    rw [signaturePlane_span]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem t ht => obtain ⟨p,rfl⟩ := ht; exact insertion_plane P hθ f hu hv p z w
  | zero => simp [infinitesimal]
  | add a b _ _ ha hb =>
    simp only [infinitesimal,map_add,LinearMap.add_apply,TensorProduct.add_tmul,TensorProduct.tmul_add] at ha hb ⊢
    rw [ha,hb]; abel
  | smul r a _ ha =>
    simp only [infinitesimal,map_smul,LinearMap.smul_apply,TensorProduct.tmul_smul,map_add] at ha ⊢
    rw [ha,smul_add, ← map_smul, ← map_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']

#print axioms insertion_lie
end RowRotation
end ClassicalFPP.OrdinaryGrading
