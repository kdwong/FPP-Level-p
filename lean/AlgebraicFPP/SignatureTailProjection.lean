import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalTailCartan
import AlgebraicFPP.OrthogonalTailEntries
import AlgebraicFPP.OrthogonalPlaneCartan

/-! The projection on compact Cartans for the two signed rows. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)))
open SectionSeven
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
open SectionEight
variable [P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hθ₁ : P₁.theta = signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t))
  (D₁ : CompactWeightData P₁)
  (hD₁ : D₁.h = signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t) P₁)

local notation "q₀" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "q₁" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁
local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "e₁" => signatureChosenCompactDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁

/-- The compact Cartan projection reads the retained signed coordinates. -/
def signatureTailProjection : D.h →ₗ[ℂ] D₁.h :=
  (q₁).symm.toLinearMap.comp
    ((LinearMap.funLeft ℂ ℂ (tailSlots hr ht)).comp (q₀).toLinearMap)

local notation "p₀" => signatureTailProjection P hr ht P₁ hθ D hD hθ₁ D₁ hD₁

theorem signatureTailProjection_coordinates (H : D.h) :
    (q₁) ((p₀) H) = (q₀) H ∘ tailSlots hr ht :=
  (q₁).apply_symm_apply ((q₀) H ∘ tailSlots hr ht)

private theorem coordinate_tail
    {a b r t : ℕ} (h : r ≤ a) (k : t ≤ b)
    {A A' g g' : Type}
    [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℝ g']
    [FiniteDimensional ℝ g'] [IsSemisimple ℝ g']
    {P : CartanPair A g} {P' : CartanPair A' g'}
    {D : CompactWeightData P} {D' : CompactWeightData P'}
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (f : Basis (Fin r ⊕ Fin t) ℂ (Dual ℂ D'.h))
    (q : D.h ≃ₗ[ℂ] (Fin a ⊕ Fin b → ℂ)) (u : D'.h ≃ₗ[ℂ] (Fin r ⊕ Fin t → ℂ))
    (p : D.h →ₗ[ℂ] D'.h)
    (he : ∀ i, e i = (LinearMap.proj i).comp q.toLinearMap)
    (hf : ∀ i, f i = (LinearMap.proj i).comp u.toLinearMap)
    (hp : ∀ v, u (p v) = q v ∘ tailSlots h k) :
    TailProjection e f p h k := by
  have hh (i : Fin r ⊕ Fin t) : (f i).comp p = e (tailSlots h k i) := by
    rw [hf,he]
    exact LinearMap.ext fun v ↦ congrFun (hp v) i
  exact ⟨fun i ↦ hh (.inl i), fun i ↦ hh (.inr i)⟩

theorem signatureTailProjection_tail (s : PlaneSigns a b ε δ) :
    TailProjection (s.basis (e₀)) ((s.tail hr ht).basis (e₁)) (p₀) hr ht := by
  apply TailProjection.oriented
  exact coordinate_tail hr ht (e₀) (e₁) (q₀) (q₁) (p₀)
    (signatureChosenCompactDualBasis_apply (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (signatureChosenCompactDualBasis_apply (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁)
    (signatureTailProjection_coordinates P hr ht P₁ hθ D hD hθ₁ D₁ hD₁)

theorem signatureTailProjection_matrix (H : D.h) :
    ((φ) H.val.val).val.submatrix (j₀) (j₀) = ((ψ) ((p₀) H).val.val).val := by
  have h := signatureChosenCompactCartanEquiv_matrix (Fin ε) (Fin a) (Fin δ) (Fin b)
    P hθ D hD H
  have h₁ := signatureChosenCompactCartanEquiv_matrix (Fin ε) (Fin r) (Fin δ) (Fin t)
    P₁ hθ₁ D₁ hD₁ ((p₀) H)
  change ((φ) H.val.val).val = _ at h
  change ((ψ) ((p₀) H).val.val).val = _ at h₁
  rw [h,h₁,signatureTailProjection_coordinates]
  ext i k
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,(tailAxes_inj (ε := ε) (δ := δ) hr ht).eq_iff,
    tailSlots_diagonal]

end ClassicalFPP.SectionSix
