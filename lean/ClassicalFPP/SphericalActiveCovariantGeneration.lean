import ClassicalFPP.SphericalActiveCovariantColumns
import ClassicalFPP.SphericalActiveWeightedContraction

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {V K : Type*} [AddCommGroup V] [Module ℂ V]
  (π₀ : K → Module.End ℂ V)
  (e : K → ((Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ) ≃ₗ[ℂ]
              (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ)))
  (φ : Module.Dual ℂ V) (S : Submodule ℂ V)

open Triangular
variable [Nonempty T]
  (a : Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ →ₗ[ℂ] Module.End ℂ V)
  (ρ : Matrix T T ℂ → Matrix T T ℂ)
  (ν : Fin (n+1) → ℝ)
local notation "s₀" => (Fintype.card T : ℝ)

/-- Contraction realizes the triangular action on the subspace of
diagonal columns represented in the given submodule. -/
theorem covariant_step
    (h₀ : ρ 0 = 0)
    (hm : ∀ k X Y, e k (X * Y) = e k X * e k Y)
    (ht : ∀ k X, (e k X).trace = X.trace)
    (ha : ∀ k X v, π₀ k (a X v) = a (e k X) (π₀ k v))
    (hS : ∀ X v, v ∈ S → a X v ∈ S)
    (hk : ∀ F : (Full) →ₗ[ℂ] V, (∀ k X, π₀ k (F X) = F (e k X)) →
      ∀ W : Full, Skew ρ W → ∀ X, a W (F X) = F ⁅W,X⁆)
    (hn : ∀ W : Full, Skew ρ (skewPart ρ W))
    (hφ : ∀ X : Full, ∀ v, φ (a X v) =
      normalizedExponent ((s₀)^2) ν (Equiv.refl _) (diagonal X) * φ v +
        φ (a (skewPart ρ X) v))
    (c : I → ℂ) (hc : c ∈ covariantColumns π₀ e φ S) :
    step (mainDiagonal (s₀) ν) (s₀) c ∈ covariantColumns π₀ e φ S := by
  obtain ⟨F,hF,hf,hc⟩ := hc
  refine ⟨matrixContraction a F, contract_mem a F S hS hF,
    fun k ↦ contract_covariant a F (e k) (π₀ k) (hm k) (ht k) (ha k) (hf k),?_⟩
  intro X
  rw [contract_apply,map_sum,← weighted_contraction ρ h₀ ν c X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hφ,hk F hf _ (hn _),hc,hc]

/-- Every diagonal coefficient is obtained from the fixed line under
the stated infinitesimal action. Dominance need not be strict. -/
theorem covariant_generation
    (h₀ : ρ 0 = 0)
    (hm : ∀ k X Y, e k (X * Y) = e k X * e k Y)
    (ht : ∀ k X, (e k X).trace = X.trace)
    (ha : ∀ k X v, π₀ k (a X v) = a (e k X) (π₀ k v))
    (hS : ∀ X v, v ∈ S → a X v ∈ S)
    (hk : ∀ F : (Full) →ₗ[ℂ] V, (∀ k X, π₀ k (F X) = F (e k X)) →
      ∀ W : Full, Skew ρ W → ∀ X, a W (F X) = F ⁅W,X⁆)
    (hn : ∀ W : Full, Skew ρ (skewPart ρ W))
    (hφ : ∀ X : Full, ∀ v, φ (a X v) =
      normalizedExponent ((s₀)^2) ν (Equiv.refl _) (diagonal X) * φ v +
        φ (a (skewPart ρ X) v))
    (u : V) (hu : u ∈ S) (hku : ∀ k, π₀ k u = u) (hv : φ u = 1)
    (hν : Antitone ν) (c : I → ℂ) :
    ∃ F : (Full) →ₗ[ℂ] V, (∀ X, F X ∈ S) ∧
      (∀ k X, π₀ k (F X) = F (e k X)) ∧ ∀ X, φ (F X) = diagonalFunctional T c X := by
  have hs : 0 < s₀ := Nat.cast_pos.mpr Fintype.card_pos
  exact all_mem (mainDiagonal (s₀) ν) (s₀) (covariantColumns π₀ e φ S)
    (mainDiagonal_antitone (s₀) ν hs hν) hs
    (constant_column π₀ e φ S u hu hku ht hv)
    (covariant_step π₀ e φ S a ρ ν h₀ hm ht ha hS hk hn hφ) c

end ClassicalFPP.SectionNine.ActiveBlock
