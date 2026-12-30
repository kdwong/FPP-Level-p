import ClassicalFPP.SphericalMomentsWeights
import AlgebraicFPP.SphericalFunctions

/-! Compact invariance of the weight on the active block. -/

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

include hκ hB in
/-- When right multiplication descends to the block up to a left
factor in the inducing subgroup, the normalized moments are invariant. -/
theorem average_right
    (Λ : Module.Dual ℂ B)
    (hr : ∀ t : Pts, ∀ a, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
    (z : B) (g : R.K) (t : Pts)
    (hz : ∀ p : Pts, (p*t).ofConv z = p.ofConv z)
    (ht : ∀ p : Pts, ∃ m ∈ M, κ p.ofConv * g = m * κ (p*t).ofConv)
    (n : ℕ) (v : X.V) :
    average Λ z n (u (F.embed (X.compactAction g v))) =
      average Λ z n (u (F.embed v)) := by
  have he : z^n * u (F.embed (X.compactAction g v)) =
      atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) (z^n*u (F.embed v)) := by
    apply hB
    intro p
    rw [regular_eval_atPoint]
    change p (z^n * u (F.embed (X.compactAction g v))) =
      (toConv p * t).ofConv (z^n*u (F.embed v))
    obtain ⟨m,hm,heq⟩ := ht (toConv p)
    rw [map_mul,map_pow,hκ,map_mul,map_pow,hz,hκ]
    have hg : R.point (κ p) (F.embed (X.compactAction g v)) =
        R.point (κ p * g) (F.embed v) := F.right (κ p) g v
    rw [hg,show κ p * g = m * κ (toConv p*t).ofConv from heq]
    exact congrArg (fun y ↦ (p z)^n * y) ((F.restriction v).property m hm _)
  rw [average_apply,average_apply,he,hr]

include hκ hB in
theorem continued_right
    (Λ : Module.Dual ℂ B)
    (hr : ∀ t : Pts, ∀ a, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
    (z : B) (g : R.K) (t : Pts)
    (hz : ∀ p : Pts, (p*t).ofConv z = p.ofConv z)
    (ht : ∀ p : Pts, ∃ m ∈ M, κ p.ofConv * g = m * κ (p*t).ofConv)
    {x : ℂ} {φ : Module.Dual ℂ B} (hφ : ∀ f, HasValue x (fun m ↦ average Λ z m f) (φ f))
    (v : X.V) :
    φ (u (F.embed (X.compactAction g v))) = φ (u (F.embed v)) := by
  apply (hφ _).unique
  exact (hφ _).congr fun m ↦ (F.average_right hB u κ hκ Λ hr z g t hz ht m v).symm

end CompactInduction
end SectionNine
end ClassicalFPP
