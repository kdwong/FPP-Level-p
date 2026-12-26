import ClassicalFPP.SectionFiveExchangeUpperParabolic
import ClassicalFPP.EnvelopingAdjunction

/-! Evaluation of the rank-one coinduced action in the specified matrix parabolic.

The inducing action is normalized by its split character, and its
nilpotent radical acts trivially. Both properties remain explicit in the
statement. Evaluation at the enveloping unit is the established counit.
Draft awaiting its first examination.
-/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

local notation "p" => exchangeNoncompact (Fin 2)
local notation "q" => exchangeUpperParabolic
local notation "n" => exchangeUpperNilradical

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
  (d : q →ₗ⁅ℂ⁆ Module.End ℂ Z)
local notation "H" => envelopingCoinduced q d
local notation "π" => EnvelopingCoinduction.action q d
local notation "E" => EnvelopingCoinduction.counit q d

/-- The inducing action on the constructed parabolic part follows from
its split character and trivial action of the nilpotent radical. -/
theorem exchangeParabolicPart_coefficient_action (r : ℂ)
    (hD : ∀ z : Z, d exchangeUpperSplit z = (2 * (r + 2)) • z)
    (hN : ∀ X : n, ∀ z : Z,
      d (LieSubalgebra.inclusion exchangeUpperNilradical_le X) z = 0)
    (Y : p) (z : Z) :
    d (exchangeUpperParabolicPart Y) z =
      ((r + 2) * exchangeFirstPlaneTrace Y.val) • z := by
  rw [exchangeUpperParabolicPart_eq_split_add_nilpotent, map_add, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hD, hN, add_zero, smul_smul]
  congr 1
  ring

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]

/-- The actual coinduced noncompact action on a compact map, evaluated
at the enveloping unit. -/
def exchangeCoinducedEvaluatedAction (j : U →ₗ[ℂ] H) : (p ⊗[ℂ] U) →ₗ[ℂ] Z :=
  (E).comp ((TensorProduct.lift (π).toLinearMap).comp
    (TensorProduct.map (exchangeNoncompact (Fin 2)).incl.toLinearMap j))

@[simp] theorem exchangeCoinducedEvaluatedAction_tmul
    (j : U →ₗ[ℂ] H) (Y : p) (u : U) :
    exchangeCoinducedEvaluatedAction d j (Y ⊗ₜ[ℂ] u) = E (π Y.val (j u)) := by
  simp [exchangeCoinducedEvaluatedAction] <;> rfl

/-- The explicit parabolic-plus-compact evaluation formula for the
actual coinduced action. The compact map intertwines the specified
symplectic action; no transition scalar is assumed. -/
theorem exchangeCoinducedEvaluatedAction_formula (r : ℂ)
    (hD : ∀ z : Z, d exchangeUpperSplit z = (2 * (r + 2)) • z)
    (hN : ∀ X : n, ∀ z : Z,
      d (LieSubalgebra.inclusion exchangeUpperNilradical_le X) z = 0)
    (j : U →ₗ[ℂ] H)
    (hK : ∀ (X : exchangeLie) (u : U), π X.val (j u) = j ⁅X, u⁆)
    (Y : p) (u : U) :
    exchangeCoinducedEvaluatedAction d j (Y ⊗ₜ[ℂ] u) =
      ((r + 2) * exchangeFirstPlaneTrace Y.val) • ((E).comp j) u +
        (1 / 2 : ℂ) • ((E).comp j) ⁅exchangeTraceGradient Y.val, u⁆ := by
  rw [exchangeCoinducedEvaluatedAction_tmul]
  have hsplit : Y.val = (exchangeUpperParabolicPart Y).val +
      (exchangeUpperCompactPart Y).val := (exchangeUpperParabolicPart_add_compact Y).symm
  calc
    E (π Y.val (j u)) =
        E (π (exchangeUpperParabolicPart Y).val (j u)) +
          E (π (exchangeUpperCompactPart Y).val (j u)) := by
      exact (congrArg (fun X : exchangeMatrix (Fin 2) ↦ E (π X (j u))) hsplit).trans
        (by rw [map_add, LinearMap.add_apply, map_add])
    _ = d (exchangeUpperParabolicPart Y) (E (j u)) +
        E (j ⁅exchangeUpperCompactPart Y, u⁆) :=
      congrArg₂ (fun a b : Z ↦ a + b)
        (EnvelopingCoinduction.counit_intertwines q d (exchangeUpperParabolicPart Y) (j u))
        (congrArg E (hK (exchangeUpperCompactPart Y) u))
    _ = _ := by
      rw [exchangeParabolicPart_coefficient_action d r hD hN]
      simp only [exchangeUpperCompactPart, smul_lie, map_smul, LinearMap.comp_apply]

/-- The Casimir transition formula now holds for the actual coinduced
action on any specified compact constituent. The only conditions on the
inducing action are its displayed split character and trivial nilpotent action. -/
theorem exchangeCoinducedEvaluatedAction_transition (r cU cT : ℂ)
    (hD : ∀ z : Z, d exchangeUpperSplit z = (2 * (r + 2)) • z)
    (hN : ∀ X : n, ∀ z : Z,
      d (LieSubalgebra.inclusion exchangeUpperNilradical_le X) z = 0)
    (j : U →ₗ[ℂ] H)
    (hK : ∀ (X : exchangeLie) (u : U), π X.val (j u) = j ⁅X, u⁆)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    exchangeCoinducedEvaluatedAction d j (i t) =
      (r + (cT - cU) / 2) • exchangeTraceCoefficient ((E).comp j) (i t) :=
  exchangeTraceCoefficient_transition ((E).comp j) r cU cT
    (exchangeCoinducedEvaluatedAction d j)
    (exchangeCoinducedEvaluatedAction_formula d r hD hN j hK) hU i hT t

/-- The degree-zero exchange row has the manuscript's coefficient
`r+(l+4)/2`, by the previously established symmetric and hook Casimir scalars. -/
theorem exchangeCoinduced_zero_row (l : ℕ) (r : ℂ)
    (hD : ∀ z : Z, d exchangeUpperSplit z = (2 * (r + 2)) • z)
    (hN : ∀ X : n, ∀ z : Z,
      d (LieSubalgebra.inclusion exchangeUpperNilradical_le X) z = 0)
    (j : exchangePolynomialDegree (J := ExchangeIndex) l →ₗ[ℂ] H)
    (hK : ∀ (X : exchangeLie) (u : exchangePolynomialDegree (J := ExchangeIndex) l),
      π X.val (j u) = j ⁅X, u⁆)
    (i : exchangeDegreeHook (Fin 2) (l + 1) →ₗ⁅ℂ,exchangeLie⁆
      (p ⊗[ℂ] exchangePolynomialDegree (J := ExchangeIndex) l))
    (t : exchangeDegreeHook (Fin 2) (l + 1)) :
    exchangeCoinducedEvaluatedAction d j (i t) =
      (r + ((l : ℂ) + 4) / 2) • exchangeTraceCoefficient ((E).comp j) (i t) := by
  let cU : ℂ := (l : ℂ) * (l + 4) / 2
  let cT : ℂ := (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + 4) + 3) / 2
  have h := exchangeCoinducedEvaluatedAction_transition d r cU cT hD hN j hK
    (exchangeCompactCasimir_degree l) i (exchangeCompactCasimir_degreeHook (l + 1)) t
  have hc : r + (cT - cU) / 2 = r + ((l : ℂ) + 4) / 2 := by
    dsimp only [cU, cT]
    push_cast
    ring
  simpa only [hc] using h

/-- The degree-one exchange row has the manuscript's coefficient
`r+(l+1)/2`, using the same evaluated action and the existing hook Casimir. -/
theorem exchangeCoinduced_one_row (l : ℕ) (r : ℂ)
    (hD : ∀ z : Z, d exchangeUpperSplit z = (2 * (r + 2)) • z)
    (hN : ∀ X : n, ∀ z : Z,
      d (LieSubalgebra.inclusion exchangeUpperNilradical_le X) z = 0)
    (j : exchangeDegreeHook (Fin 2) l →ₗ[ℂ] H)
    (hK : ∀ (X : exchangeLie) (u : exchangeDegreeHook (Fin 2) l),
      π X.val (j u) = j ⁅X, u⁆)
    (i : exchangePolynomialDegree (J := ExchangeIndex) (l + 1) →ₗ⁅ℂ,exchangeLie⁆
      (p ⊗[ℂ] exchangeDegreeHook (Fin 2) l))
    (t : exchangePolynomialDegree (J := ExchangeIndex) (l + 1)) :
    exchangeCoinducedEvaluatedAction d j (i t) =
      (r + ((l : ℂ) + 1) / 2) • exchangeTraceCoefficient ((E).comp j) (i t) := by
  let cU : ℂ := ((l : ℂ) * (l + 4) + 3) / 2
  let cT : ℂ := ((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + 4) / 2
  have h := exchangeCoinducedEvaluatedAction_transition d r cU cT hD hN j hK
    (exchangeCompactCasimir_degreeHook l) i (exchangeCompactCasimir_degree (l + 1)) t
  have hc : r + (cT - cU) / 2 = r + ((l : ℂ) + 1) / 2 := by
    dsimp only [cU, cT]
    push_cast
    ring
  simpa only [hc] using h

end ClassicalFPP.SectionFive
