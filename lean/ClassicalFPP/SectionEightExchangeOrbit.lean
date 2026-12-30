import ClassicalFPP.SectionEightExchangeCriterion
import ClassicalFPP.SectionEightExchangeQuadratic
import ClassicalFPP.SectionEightActiveDiagonalTrace
import ClassicalFPP.SectionEightRotationStabilizer

/-! The adjoint translates in the exchange parabolic. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
open SectionSix Active
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix J J ℂ
local notation "θ" => complexificationLieEquiv P.theta
open SphericalMoments
variable (i : Fin r)
local notation "a₁" => i.castSucc
local notation "a₂" => i.succ
local notation "h₁₂" => (Fin.castSucc_lt_succ.ne : i.castSucc ≠ i.succ)
local notation "F₀" => pairFrame hd a₁ a₂ h₁₂
local notation "W" => C.project (F₀)
local notation "H" => C.splitAxis hd a₁ - C.splitAxis hd a₂
local notation "S" => C.splitAxis hd a₁ + C.splitAxis hd a₂
local notation "T₀" => ((C.splitCoroot hd a₁ : P.k) : 𝔤) + ((C.splitCoroot hd a₂ : P.k) : 𝔤)
local notation "Y₀" => C.blockElement hd (exchangeHeight i)
local notation "q" => C.splitParabolic hd
local notation "q₀" => C.exchangeParabolic hd i

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)

variable (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "σ" => atPoint p P.adjoint
local notation "X" => W (σ (H))
variable (hfix : (atPoint p P.adjoint) (C.blockElement hd (exchangeHeight i)) =
    C.blockElement hd (exchangeHeight i))

theorem exchange_rotation_mem (j : Fin 4) : (C.rotation (F₀) j).val ∈ q₀ := by
  apply Submodule.mem_iSup_of_mem ⟨0,le_refl 0⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅Y₀,(C.rotation (F₀) j).val⁆ = (0:ℂ) • _
  rw [C.exchange_rotation,zero_smul]

include hfix in
theorem exchange_translated {Y : 𝔤} (hy : Y ∈ q) : σ Y ∈ q₀ := by
  let U := atPointLieEquiv p P.adjoint P.preservesBracket
  have hu (Z : 𝔤) : U Z = σ Z := atPointLieEquiv_apply _ _ _ _
  have he := map_mem_nonnegativeAdjoint U (Y₀) (C.split_le_exchange hd i hy)
  rw [hu,hu,hfix] at he
  exact he

include hA hK hfix

theorem exchange_fixed : σ (S) = S ∧ σ (T₀) = T₀ :=
  C.active_wall_fixed hd a₁ a₂ h₁₂ hA hK p (exchangeHeight i)
    (fun j ↦ (exchangeHeight_pos i j).le) (exchange_pair_fibre i) (exchangeHeight_pos i a₁) hfix

theorem exchange_spectator (Z : 𝔤) (j : Fin (r+1)) (hj : j ≠ a₁) (hk : j ≠ a₂) :
    C.axial hd (σ Z) j = C.axial hd Z j :=
  C.axial_fixed hd hA hK p Z j (C.spectator_wall_fixed hd hA hK p (exchangeHeight i)
    (fun k ↦ (exchangeHeight_pos i k).le) hfix j (exchangeHeight_pos i j)
    (exchange_other_fibre i j hj hk))

theorem exchange_sum (Z : 𝔤) :
    C.axial hd (σ Z) a₁ + C.axial hd (σ Z) a₂ = C.axial hd Z a₁ + C.axial hd Z a₂ :=
  C.axial_sum_fixed hd a₁ a₂ hA hK p (C.exchange_fixed hd i hA hK p hfix).1 Z

theorem exchange_traceless : X ∈ traceless :=
  C.orbit_traceless hd a₁ a₂ h₁₂ hA hK p (C.exchange_fixed hd i hA hK p hfix).1

theorem exchange_square_identity : X * X = 1 := by
  obtain ⟨hs,ht⟩ := C.exchange_fixed hd i hA hK p hfix
  exact C.orbit_square hd a₁ a₂ h₁₂ hA hK p hs ht

theorem exchange_trace (Z : 𝔤) :
    (W (σ Z) * X).trace + (W (σ Z)).trace = 2 * (Fintype.card (Fin 2) : ℂ) * C.axial hd Z a₁ := by
  obtain ⟨hs,ht⟩ := C.exchange_fixed hd i hA hK p hfix
  exact C.orbit_trace_first hd a₁ a₂ h₁₂ hA hK p hs ht Z

theorem exchange_quadratic (Z : 𝔤) (hz : Z ∈ q) :
    let U := W (σ Z)
    X * (X * U - U * X) - (X * U - U * X) * X = (X * U - U * X) + (X * U - U * X) :=
  C.orbit_quadratic hd a₁ a₂ h₁₂ p (C.exchange_fixed hd i hA hK p hfix).1
    Fin.castSucc_lt_succ Z hz

end ClassicalFPP.SectionEight.StarCoordinates
