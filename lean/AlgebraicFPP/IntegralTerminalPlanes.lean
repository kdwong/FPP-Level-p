import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalAxes
import AlgebraicFPP.IntegralTerminalRotations

/-! The restriction of the correction to the four coordinates of each discrete plane. -/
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
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes R.c R.d

variable (M : LineAxes P hθ f) (hf : 0 < R.f)


open IntegralDatum RowRotation BlockAxes WithConv
local notation "E" => Fin (R.c+R.d) ⊕ Fin R.c
local notation "Pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

/-- The four coordinate vectors used in the two copies of plane number t. -/
def discreteCoordinates (R : IntegralDatum) (t : Fin R.r) :
    Bool ⊕ Bool → Fin (R.c+R.d) ⊕ Fin R.c :=
  let u := fun b : Bool ↦ R.realNumbering (if b then R.plusAxis t else R.minusAxis t)
  Sum.elim (fun b ↦ Sum.inl (firstAxes R.c R.d (u b))) (fun b ↦ Sum.inr (u b))

def agreesOnPlanes (X Y : G) : Prop :=
  ∀ t : Fin R.r, ∀ i j : Bool ⊕ Bool,
    L X (f.axis (discreteCoordinates R t i)) (f.axis (discreteCoordinates R t j)) =
    L Y (f.axis (discreteCoordinates R t i)) (f.axis (discreteCoordinates R t j))

variable {P hθ f}
namespace LineAxes

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] ρ in
theorem fixes_planes (e : (G) ≃ₗ⁅ℂ⁆ (G)) (s : Fin (R.c+R.d) → ℂ)
    (he : ∀ X i j, L (e X) (f.axis i) (f.axis j) * Sum.elim s (fun _ ↦ (1:ℂ)) j =
      Sum.elim s (fun _ ↦ (1:ℂ)) i * L X (f.axis i) (f.axis j))
    (hs : ∀ t : Fin R.r, s ((u₀) (R.realNumbering (R.plusAxis t))) = 1 ∧
      s ((u₀) (R.realNumbering (R.minusAxis t))) = 1) (X : G) :
    agreesOnPlanes f X (e X) := by
  intro t i j
  have ht (x : Bool ⊕ Bool) :
      Sum.elim s (fun _ ↦ (1:ℂ)) (discreteCoordinates R t x) = 1 := by
    rcases x with (_|_)|b
    · exact (hs t).2
    · exact (hs t).1
    · rfl
  have h := he X (discreteCoordinates R t i) (discreteCoordinates R t j)
  rw [ht,ht,mul_one,one_mul] at h
  exact h.symm

local notation "F" => (M.blocks hf).F
include M hf in
theorem fixes_blocks
    (e : (G) ≃ₗ⁅ℂ⁆ (G)) (s : Fin (R.c+R.d) → ℂ)
    (hs : ∀ i, s i * s i = 1)
    (he : ∀ X i j, L (e X) (f.axis i) (f.axis j) * Sum.elim s (fun _ ↦ (1:ℂ)) j =
      Sum.elim s (fun _ ↦ (1:ℂ)) i * L X (f.axis i) (f.axis j))
    (h : ∀ i, s ((u₀) i) = 1) (i : Fin R.blockNumber) :
    e ((F).axis i) = (F).axis i := by
  have hh (t : R.Axis) : e (realEntry P hθ f t) = realEntry P hθ f t := by
    rw [M.correct_entry e s hs he, h, one_smul]
  obtain ⟨j|j,rfl⟩ := R.slot.surjective i
  · rw [blocks_line,hh]
  rw [blocks_plane,map_add,hh,hh]

#print axioms fixes_planes
#print axioms fixes_blocks
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
