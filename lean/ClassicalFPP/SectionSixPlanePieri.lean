import ClassicalFPP.SectionSixEquivariantExterior
import ClassicalFPP.SectionSixFilledAxes

/-! The two orthogonal exterior maps, including the filled plane factors. -/

noncomputable section
open Module ClassicalFPP.LieCochain
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

namespace IntegralDatum
variable (R : IntegralDatum)

open Representation
variable {K : Type} [Group K] (ρ : Representation ℂ K R.SmallSpace)
  (B : LinearMap.BilinForm ℂ R.SmallSpace)
  (hB : ∀ k x y, B (ρ k x) (ρ k y) = B x y)
  (hl : ∀ i, B (Pi.basisFun ℂ _ (R.realAxis i)) = R.lineDual i)

include hB hl in
private theorem deletion (n : ℕ) :
    ∃ D : (ρ.tprod (columnAction ρ (R.r + n))).IntertwiningMap
        (columnAction ρ (R.r + (n - 1))),
      ∀ i u, D (Pi.basisFun ℂ _ (R.realAxis i) ⊗ₜ[ℂ] R.fill n u) =
        R.fill (n - 1) (removeAxis (Pi.basisFun ℂ _) i n u) := by
  cases n with
  | zero =>
    refine ⟨0, fun i u ↦ ?_⟩
    exact (map_zero (R.fill _)).symm
  | succ n =>
    refine ⟨contractionIntertwiner ρ B hB (R.r + n), fun i u ↦ ?_⟩
    change exteriorContraction (B (Pi.basisFun ℂ _ (R.realAxis i))) (R.r + n)
        (R.fill (n + 1) u) =
      R.fill n (exteriorContraction ((Pi.basisFun ℂ _).coord i) n u)
    rw [hl]
    exact R.fill_contract i u

include hB hl in
/-- The intertwiner is defined on the full small defining
representation. Its values on the real vectors are the prescribed
operations on the remaining exterior column. -/
theorem plane_pieri (op : Operation) :
    ∃ D : (ρ.tprod (columnAction ρ (R.r + R.odd.card))).IntertwiningMap
        (columnAction ρ (R.r + op.degree R.odd.card)),
      ∀ i u, D (Pi.basisFun ℂ _ (R.realAxis i) ⊗ₜ[ℂ] R.fill R.odd.card u) =
        R.fill (op.degree R.odd.card) (op.act R i u) := by
  cases op with
  | contract => exact R.deletion ρ B hB hl _
  | insert =>
    refine ⟨wedgeIntertwiner ρ (R.r + R.odd.card), fun i u ↦ ?_⟩
    exact R.fill_insert i u

end IntegralDatum
end ClassicalFPP.SectionSix
