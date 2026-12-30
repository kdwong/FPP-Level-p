import ClassicalFPP.SectionNineRaised
import ClassicalFPP.SectionNineSymplectic

/-! The connected orthogonal tensor occurrence on the first noncompact
level. The proof uses only the stated matrix weights and coroots. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing


structure Coordinates (D : CompactWeightData P) (n : ℕ) (odd : Bool) where
  q : D.h ≃ₗ[ℂ] (Fin n → ℂ)
  roots : ∀ μ : Fin n → ℕ, Antitone μ → ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
    ∃ (r : Fin n → ℝ) (m : ℕ), Root odd μ r m ∧ α.1.toLinear = weight q r ∧
      (weight q (row μ) (D.coroot α)).re = m
  vector : ∀ (μ : Fin n → ℕ) v, Shift odd μ v → ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧
    ∀ Y : D.h, ⁅((Y : P.k) : 𝔤),u⁆ = weight q v Y • u
  spectrum : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
    ∀ (t : ℂ) (w : 𝔤), w ∈ P.p → w ≠ 0 →
      ⁅(((TypeC.diag q x : D.h) : P.k) : 𝔤),w⁆ = t • w → t.re ≤ 2

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
theorem Coordinates.neighbor (C : Coordinates D n odd)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    {δ : CompactType A₀} {τ : Fin n → ℕ} (hμ : Antitone μ)
    (hδ : D.IsHighestWeight δ (weight C.q (row μ)))
    (hv : Shift odd μ v) (he : row τ = row μ + v) :
    ∃ θ, D.IsHighestWeight θ (weight C.q (row τ)) ∧ D.IsNeighbor δ θ := by
  rw [he, map_add]
  apply SectionSeven.compact_neighbor_of_tests D hA hconn δ hδ (C.vector μ v hv)
  intro α ha m hm
  obtain ⟨a,k,hr,hα,hk⟩ := C.roots μ hμ α ha
  have hkm : k = m := by
    rw [hm,Complex.natCast_re] at hk
    exact (Nat.cast_injective hk).symm
  subst k
  obtain ⟨x,hx,ht⟩ := hv.test hr
  refine ⟨TypeC.diag C.q x,fun t w hp hn hw ↦ (C.spectrum x hx t w hp hn hw).trans_lt ?_⟩
  have heval : (α.1 (TypeC.diag C.q x)).re = a ⬝ᵥ x := by
    change ((α.1.toLinear : Module.Dual ℂ D.h) _).re = _
    rw [hα,weight_real]
  simpa only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,
    Complex.one_re,Complex.one_im,add_zero,zero_mul,sub_zero,weight_real,heval] using ht

end TypeBD
end ClassicalFPP.SectionNine
