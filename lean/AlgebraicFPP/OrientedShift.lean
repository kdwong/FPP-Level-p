import AlgebraicFPP.OrthogonalPlaneSigns
import AlgebraicFPP.OrientedSites

/-! Reorienting the last coordinate in even dimension fixes the
compact half-sum. In particular the coordinates of the shifted
highest weight are the signed sites of the two rows. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionSix

theorem RowSigns.site {n ε : ℕ} (r : RowSigns n ε) (α : Weight n) (t : ℝ) (i : Fin n) :
    realSite (flipBy r.flip (fun j ↦ (α j : ℝ) + t)) ε i =
      flipBy r.flip (fun j ↦ (SectionSix.site α ε j : ℝ) + t) i := by
  have eq : (fun j ↦ (SectionSix.site α ε j : ℝ) + t) =
      realSite (fun j ↦ (α j : ℝ) + t) ε := funext fun j ↦ (realSite_translate α t j).symm
  rw [eq]
  cases hf : r.flip i with
  | false => simp [realSite,flipBy,hf]
  | true =>
    obtain ⟨he,hi⟩ := r.terminal i hf
    simp [realSite,flipBy,hf,hi,he]

namespace PlaneSigns

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)

def flip : (Fin a ⊕ Fin b) → Bool := Sum.elim s.top.flip s.bottom.flip

section
variable {H : Type} [AddCommGroup H] [Module ℂ H]
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H))

theorem weightMap (x : Fin a ⊕ Fin b → ℝ) :
    realCoordinateWeightMap (s.basis e) x = realCoordinateWeightMap e (flipBy s.flip x) := by
  apply (s.basis e).repr.injective
  ext i
  rw [realCoordinateWeightMap_coefficients,s.repr,realCoordinateWeightMap_coefficients]
  cases i with
  | inl i =>
    cases hf : s.top.flip i <;> simp [units,RowSigns.unit,flipBy,flip,hf,Units.smul_def]
  | inr i =>
    cases hf : s.bottom.flip i <;> simp [units,RowSigns.unit,flipBy,flip,hf,Units.smul_def]

theorem grading (T : H) (x : Fin a ⊕ Fin b → ℝ) (h : ∀ i, (s.basis e i T).re = x i)
    (i : Fin a ⊕ Fin b) : (e i T).re = flipBy s.flip x i := by
  rw [flipBy,← h,s.apply]
  cases i with
  | inl i =>
    cases hf : s.top.flip i <;> simp [units,flip,RowSigns.unit,hf,Units.smul_def]
  | inr i =>
    cases hf : s.bottom.flip i <;> simp [units,flip,RowSigns.unit,hf,Units.smul_def]

theorem translate (μ : Dual ℂ H) (α : Weight a) (β : Weight b) (t : ℝ)
    (hμI : ∀ i, (s.basis e).repr μ (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (s.basis e).repr μ (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ)) :
    (∀ i, e.repr μ (.inl i) = (flipBy s.top.flip (fun j ↦ (α j : ℝ) + t) i : ℂ)) ∧
    (∀ j, e.repr μ (.inr j) = (flipBy s.bottom.flip (fun i ↦ (β i : ℝ) + t) j : ℂ)) := by
  have he : μ = realCoordinateWeightMap (s.basis e)
      (Sum.elim (fun i ↦ (α i : ℝ) + t) (fun j ↦ (β j : ℝ) + t)) := by
    apply eq_realCoordinateWeightMap_of_coefficients
    rintro (i|j)
    · exact hμI i
    exact hμK j
  rw [s.weightMap] at he
  constructor <;> intro i <;> rw [he, realCoordinateWeightMap_coefficients] <;> rfl

end

theorem sites_eq (α : Weight a) (β : Weight b) (t : ℝ) :
    Sum.elim (realSite (flipBy s.top.flip (fun i ↦ (α i : ℝ) + t)) ε)
        (realSite (flipBy s.bottom.flip (fun j ↦ (β j : ℝ) + t)) δ) =
      flipBy s.flip (fun u ↦ ((Sum.elim (site α ε) (site β δ) u : ℕ) : ℝ) + t) := by
  funext u
  cases u with
  | inl i => exact s.top.site α t i
  | inr j => exact s.bottom.site β t j
end PlaneSigns

variable {a b ε δ : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

theorem oriented_shifted_weight (s : PlaneSigns a b ε δ) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (μ : Dual ℂ D.h) (α : Weight a) (β : Weight b) (t : ℝ)
    (hμI : ∀ i, (s.basis (basis₀)).repr μ (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (s.basis (basis₀)).repr μ (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ)) :
    μ + (2 : ℂ) • D.rho = realCoordinateWeightMap (basis₀)
      (flipBy s.flip (fun u ↦ ((Sum.elim (site α ε) (site β δ) u : ℕ) : ℝ) + t)) := by
  have h := s.translate (H := D.h) (basis₀) μ α β t hμI hμK
  exact (signature_original_shifted_weight_real_sites P D hθ hD hpos hε hδ μ
    (flipBy s.top.flip (fun i ↦ (α i : ℝ) + t))
    (flipBy s.bottom.flip (fun j ↦ (β j : ℝ) + t)) h.1 h.2).trans
      (congrArg (realCoordinateWeightMap (basis₀)) (s.sites_eq α β t))

end ClassicalFPP.SectionSix
