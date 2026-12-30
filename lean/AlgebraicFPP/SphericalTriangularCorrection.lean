import AlgebraicFPP.SphericalOrbitCoordinates
import ClassicalFPP.SphericalMomentsDualCoordinates

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule Langlands.LinearAlgebraicGroups

open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)
local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ι : Type} [Fintype ι]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


private def lowerBlock : (Big) →ₗ[ℂ] (Mat) where
  toFun := Matrix.toBlocks₂₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In a coarser parabolic the strictly lower block is removed by
a compact correction in the prescribed transverse directions. -/
theorem upper_correction (W : l →ₗ[ℂ] Big) (E G : ι → Mat) (D : ι → l)
    (hf : ∀ C : Mat, ∑ j, (Matrix.trace (E j*C) / (Fintype.card T : ℂ)) • G j = C)
    (hw : ∀ j, W (D j) = generator (E j) (G j))
    (q r : LieSubalgebra ℂ l) (hq : ∀ Y ∈ r, (W Y).toBlocks₂₁ = 0 → Y ∈ q)
    (hr : ∀ j, D j ∈ r)
    (a : l →ₗ[ℂ] (I → ℂ)) (ha : ∀ j, a (D j) = 0)
    (Z : l) (hz : Z ∈ r) :
    ∃ U : q, Z = U.val + ∑ j, lower (E j) (W Z) • D j ∧ a U.val = a Z := by
  let V := ∑ j, lower (E j) (W Z) • D j
  have hv : V ∈ r := r.toSubmodule.sum_mem fun j _ ↦ r.smul_mem (lower (E j) (W Z)) (hr j)
  have he : lowerBlock (W V) = lowerBlock (W Z) := by
    simp only [V,map_sum,map_smul,hw]
    exact lower_sum E G (W Z) hf
  have hu : Z - V ∈ q := by
    apply hq _ (r.sub_mem hz hv)
    change lowerBlock (W (Z-V)) = 0
    rw [map_sub,map_sub,he,sub_self]
  refine ⟨⟨Z-V,hu⟩,(sub_add_cancel Z V).symm,?_⟩
  change a (Z - V) = a Z
  simp only [map_sub,V,map_sum,map_smul,ha,smul_zero,Finset.sum_const_zero,sub_zero]

include hκ in
/-- The coefficients of the compact correction are restrictions of regular
matrix coefficients. Its subtraction preserves all diagonal traces. -/
theorem regular_correction (W : l →ₗ[ℂ] Big) (E G : ι → Mat)
    (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (hf : ∀ C : Mat, ∑ j, (Matrix.trace (E j*C) / (Fintype.card T : ℂ)) • G j = C)
    (hw : ∀ j, W (P.inclusion (coordinateTangentMap u (D j))) = generator (E j) (G j))
    (q r : LieSubalgebra ℂ l) (hq : ∀ Y ∈ r, (W Y).toBlocks₂₁ = 0 → Y ∈ q)
    (hr : ∀ j, P.inclusion (coordinateTangentMap u (D j)) ∈ r)
    (a : l →ₗ[ℂ] (I → ℂ)) (ha : ∀ j, a (P.inclusion (coordinateTangentMap u (D j))) = 0)
    (Z : l) (p : B →ₐ[ℂ] ℂ) (hz : R.pair.adjoint (κ p) Z ∈ r) :
    ∃ U : q, R.pair.adjoint (κ p) Z = U.val +
      ∑ j, p (lowerFunction u P W Z (E j)) • P.inclusion (coordinateTangentMap u (D j)) ∧
      a U.val = a (R.pair.adjoint (κ p) Z) := by
  simp only [lowerFunction_point u κ hκ]
  exact upper_correction W E G (fun j ↦ P.inclusion (coordinateTangentMap u (D j)))
    hf hw q r hq hr a ha _ hz

end CompactInduction
end SectionNine
end ClassicalFPP
