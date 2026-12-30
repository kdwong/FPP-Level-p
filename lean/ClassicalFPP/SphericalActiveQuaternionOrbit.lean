import ClassicalFPP.SphericalActiveTotalProjection
import ClassicalFPP.SphericalMomentsQuaternionBlock

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "T" => (Fin 2)
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


open SphericalMoments
open private scalar_of_adjugate from ClassicalFPP.SphericalMomentsQuaternionBlock

/-- On a pair of quaternionic lines the trace identities determine the norm
and height of every self-adjoint translate of the grading. -/
theorem quaternionic_orbit (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n)
    (hp : e (pairAxis T i) = pairAxis T i)
    (ha : ∀ j, j ≠ i.castSucc → j ≠ i.succ → e (axis T j) = axis T j)
    (hs : ∀ j k, (entry (e (direction T i)) j k).adjugate = entry (e (direction T i)) k j) :
    Supported i (e (direction T i)) ∧
    let X := compress i (e (direction T i))
    X.toBlocks₁₁ = height X • (1 : Small) ∧ X.toBlocks₂₂ = -height X • (1 : Small) ∧
      X * X = 1 ∧ ∀ j, Matrix.trace (X.toBlocks₁₂ * (quaternionUnit j).adjugate) =
        Matrix.trace (quaternionUnit j * X.toBlocks₂₁) := by
  have h := orbit_support i e (one_fixed e i hp ha) ha (fun j _ _ ↦
    entry_scalar (X := e (direction T i)) (j := j)
      (scalar_of_adjugate _ (hs j j)))
  have ht := grading_traces e (direction_supported i) h (direction_compress i)
  refine ⟨h, ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := quaternionic_block (compress i (e (direction T i)))
    (hs i.castSucc i.castSucc) (hs i.succ i.succ) (hs i.castSucc i.succ) ht.1 ht.2
  exact ⟨h₁,h₂,h₃,fun j ↦ h₄ (quaternionUnit j)⟩

end ClassicalFPP.SectionNine.ActiveBlock
