import ClassicalFPP.SectionSixStandardCompactPositive
import ClassicalFPP.SectionSixLattice

/-! The manuscript sites are the actual coordinates of mu + 2 rho_c. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem complex_half_parity_fin {ε : ℕ} (hε : ε ≤ 1) :
    (if Nonempty (Fin ε) then (1 / 2 : ℂ) else 0) = (ε : ℂ) / 2 := by
  have he : ε = 0 ∨ ε = 1 := by omega
  rcases he with rfl | rfl
  · have hn : ¬ Nonempty (Fin 0) := fun ⟨i⟩ ↦ Fin.elim0 i
    rw [if_neg hn]
    norm_num
  · have hp : Nonempty (Fin 1) := ⟨0⟩
    rw [if_pos hp]
    norm_num

theorem complexTwoRow_basis_coordinates {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Basis (Fin a ⊕ Fin b) ℂ V) (u : Fin a → ℂ) (v : Fin b → ℂ) :
    (∀ i, e.repr ((∑ j, u j • e (.inl j)) + ∑ k, v k • e (.inr k)) (.inl i) = u i) ∧
    (∀ k, e.repr ((∑ j, u j • e (.inl j)) + ∑ l, v l • e (.inr l)) (.inr k) = v k) := by
  constructor <;> intro i <;> simp [Finsupp.single_apply]

theorem complexTwoRow_shifted_basis_coordinates {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Basis (Fin a ⊕ Fin b) ℂ V) (u : Fin a → ℂ) (v : Fin b → ℂ) (μ ρ : V)
    (hρ : ρ = (∑ j, u j • e (.inl j)) + ∑ k, v k • e (.inr k)) :
    (∀ i, e.repr (μ + (2 : ℂ) • ρ) (.inl i) = e.repr μ (.inl i) + 2 * u i) ∧
    (∀ k, e.repr (μ + (2 : ℂ) • ρ) (.inr k) = e.repr μ (.inr k) + 2 * v k) := by
  have hc := complexTwoRow_basis_coordinates e u v
  constructor
  · intro i
    rw [map_add, map_smul]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hρ, hc.1 i]
  · intro k
    rw [map_add, map_smul]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hρ, hc.2 k]

variable {a b ε δ : ℕ} {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (hε : ε ≤ 1) (hδ : δ ≤ 1)

include hpos hε hδ in
theorem signature_original_compact_rho :
    D.rho =
      (∑ i : Fin a, (((a - (i.val + 1) : ℕ) : ℂ) + (ε : ℂ) / 2) •
        signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD (.inl i)) +
      ∑ k : Fin b, (((b - (k.val + 1) : ℕ) : ℂ) + (δ : ℂ) / 2) •
        signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD (.inr k) := by
  have hr := signature_standard_positive_compact_rho (Fin ε) (Fin δ) P D hθ hD hpos
  simpa only [complex_half_parity_fin hε, complex_half_parity_fin hδ] using hr

include hpos hε hδ in
theorem signature_original_shifted_weight_coordinates (μ : Module.Dual ℂ D.h) :
    let e := signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
    (∀ i : Fin a, e.repr (μ + (2 : ℂ) • D.rho) (.inl i) =
      e.repr μ (.inl i) + 2 * ((a - (i.val + 1) : ℕ) : ℂ) + ε) ∧
    (∀ k : Fin b, e.repr (μ + (2 : ℂ) • D.rho) (.inr k) =
      e.repr μ (.inr k) + 2 * ((b - (k.val + 1) : ℕ) : ℂ) + δ) := by
  let e := signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
  have hr : D.rho =
      (∑ i : Fin a, (((a - (i.val + 1) : ℕ) : ℂ) + (ε : ℂ) / 2) • e (.inl i)) +
      ∑ k : Fin b, (((b - (k.val + 1) : ℕ) : ℂ) + (δ : ℂ) / 2) • e (.inr k) := by
    simpa only [e, signatureChosenCompactDualBasis_apply] using
      signature_original_compact_rho P D hθ hD hpos hε hδ
  have hc := complexTwoRow_shifted_basis_coordinates e
    (fun i ↦ ((a - (i.val + 1) : ℕ) : ℂ) + (ε : ℂ) / 2)
    (fun k ↦ ((b - (k.val + 1) : ℕ) : ℂ) + (δ : ℂ) / 2) μ D.rho hr
  constructor
  · intro i
    change e.repr (μ + (2 : ℂ) • D.rho) (.inl i) = _
    rw [hc.1 i]
    ring
  · intro k
    change e.repr (μ + (2 : ℂ) • D.rho) (.inr k) = _
    rw [hc.2 k]
    ring

include hpos hε hδ in
theorem signature_original_shifted_weight_eq_sites (μ : Module.Dual ℂ D.h)
    (α : Fin a → ℝ) (β : Fin b → ℝ)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inl i) =
      (α i : ℂ))
    (hμK : ∀ k, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inr k) =
      (β k : ℂ)) :
    (∀ i : Fin a, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr
      (μ + (2 : ℂ) • D.rho) (.inl i) = (realSite α ε i : ℂ)) ∧
    (∀ k : Fin b, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr
      (μ + (2 : ℂ) • D.rho) (.inr k) = (realSite β δ k : ℂ)) := by
  have hc := signature_original_shifted_weight_coordinates P D hθ hD hpos hε hδ μ
  constructor
  · intro i
    rw [hc.1 i, hμI i]
    simp only [realSite]
    push_cast
    ring
  · intro k
    rw [hc.2 k, hμK k]
    simp only [realSite]
    push_cast
    ring

end ClassicalFPP.SectionSix
