import AlgebraicFPP.SphericalFrobenius

/-! Rank-one intertwiners from normalized parabolic eigenfunctionals. -/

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

variable {Y : GK.{0} R.pair} (G : CompactInduction R M Y) {q : LieSubalgebra ℂ l}

/-- Restriction of regular functions to a family of compact points. -/
def restrictTo {L : Type} (u : L → R.K) : Y.V →ₗ[ℂ] (L → ℂ) :=
  LinearMap.pi fun a ↦ (R.point (u a)).toLinearMap.comp G.embed

/-- If a linear functional vanishes on the kernel of restriction, it
is integration against a linear functional on the functions on the
chosen family of compact points. -/
theorem factor_restriction {L : Type} (u : L → R.K) (φ : Module.Dual ℂ Y.V)
    (hs : ∀ w, (∀ a, R.point (u a) (G.embed w) = 0) → φ w = 0) :
    ∃ J : Module.Dual ℂ (L → ℂ), ∀ w, J (fun a ↦ R.point (u a) (G.embed w)) = φ w := by
  let t := G.restrictTo u
  have hk : LinearMap.ker t ≤ LinearMap.ker φ := by
    intro w hw
    exact hs w fun a ↦ congrFun (LinearMap.mem_ker.mp hw) a
  let H := ((LinearMap.ker t).liftQ φ hk).comp t.quotKerEquivRange.symm.toLinearMap
  obtain ⟨J,hJ⟩ := H.exists_extend
  refine ⟨J,fun w ↦ ?_⟩
  change (J.comp (LinearMap.range t).subtype) ⟨t w, ⟨w,rfl⟩⟩ = _
  rw [hJ]
  change (LinearMap.ker t).liftQ φ hk (t.quotKerEquivRange.symm ⟨t w, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- A normalized eigenfunctional supported on the specified compact
points gives an intertwiner by left integration at those points. -/
theorem rank_map {L : Type} (u : L → R.K)
    (hspan : ∀ Z : l, ∃ U : q, ∃ k : R.pair.group.Lie, Z = U.val + R.pair.embedding k)
    (χ : q → ℂ) (hχ : ∀ (U : q) v, F.value (X.lieAction U.val v) = χ U * F.value v)
    (φ : Module.Dual ℂ Y.V)
    (hM : ∀ m ∈ M, ∀ w, φ (Y.compactAction m w) = φ w)
    (hφ : ∀ (U : q) w, φ (Y.lieAction U.val w) = χ U * φ w)
    (h1 : φ G.spherical = 1)
    (hs : ∀ w, (∀ a, R.point (u a) (G.embed w) = 0) → φ w = 0) :
    ∃ f : Y ⟶ X, ∃ J : Module.Dual ℂ (L → ℂ),
      (∀ z, J (fun _ ↦ z) = z) ∧ ∀ w k, R.point k (F.embed (GK.linear f w)) =
        J (fun a ↦ R.point (u a * k) (G.embed w)) := by
  obtain ⟨f,hf,_⟩ := F.existsUnique_map hspan χ hχ φ hM hφ
  obtain ⟨J,hJ⟩ := G.factor_restriction u φ hs
  refine ⟨f,J,?_,?_⟩
  · intro z
    have h := hJ (z • G.spherical)
    simpa only [map_smul,G.spherical_embed,map_one,smul_eq_mul,h1,mul_one] using h
  · intro w k
    rw [← F.value_at,← GK.group,hf,← hJ]
    exact congrArg J (funext fun a ↦ G.right (u a) k w)

end CompactInduction
end SectionNine
end ClassicalFPP
