import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureDecomposition
import AlgebraicFPP.SignatureSplitElement

/-! The split axes of the principal series, in either ordering of the two compact rows. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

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
    {c d : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes c d

structure LineAxes where
  F : SplitMatrices P c (Idx)
  n : ℂ
  matrix : F.L = (L)
  grading : ∀ x : Fin c → ℝ, F.H x = ((J₀) (pairedElement (u₀) (fun i ↦ (x i:ℂ)))).val
  axes : ∀ i, F.axis i = ((J₀) (pairedBasis (c+d) c ((u₀) i,i))).val
  nz : ∀ i, F.axis i ≠ 0
  perpendicular : ∀ i j, i ≠ j → κ (F.axis i) (F.axis j) = 0
  norm : ∀ i, κ (F.axis i) (F.axis i) = n

theorem line_axes (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1) : Nonempty (LineAxes P hθ f) := by
  let v : (Fin c × Unit) ↪ Fin c :=
    ⟨Prod.fst,fun _ _ h ↦ Prod.ext h (Subsingleton.elim _ _)⟩
  let u := v.trans (u₀)
  obtain ⟨D,z,hD,hH,hx,hn,ho,hz⟩ := signature_decomposition P hθ hp hc f u v
  refine ⟨D,z,hD,?_,?_,hn,ho,hz⟩
  · intro x
    rw [hH,pairedElement,map_sum,Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_unique,map_smul,Submodule.coe_smul,element,pairedBasis,Basis.tensorProduct_apply]
    rfl
  · intro i
    rw [hx,Fintype.sum_unique]
    rfl

#print axioms line_axes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
