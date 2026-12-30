import AlgebraicFPP.Symplectic.TraceCoordinates
import ClassicalFPP.CartanHermitianCore

/-! The Killing form on real Levi subalgebras and their compact parts. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "κ" => killingForm ℂ 𝔤
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g₀

/-- The ambient Killing form restricts nondegenerately to a real
Cartan-stable Lie subalgebra. Hence its adjoint trace vanishes. -/
theorem trace_ad_eq_zero_of_cartan_stable (L : LieSubalgebra ℂ 𝔤)
    (hr : ∀ X ∈ L, σ X ∈ L) (ht : ∀ X ∈ L, θ X ∈ L)
    (Y : L) : LinearMap.trace ℂ L (ad ℂ L Y) = 0 := by
  let b : LinearMap.BilinForm ℂ L := (κ).compl₁₂ L.incl.toLinearMap L.incl.toLinearMap
  have hs : b.IsSymm := ⟨fun X Z ↦ LieModule.traceForm_comm ℂ 𝔤 𝔤 X.val Z.val⟩
  have hn : b.Nondegenerate := by
    apply hs.isRefl.nondegenerate_iff_separatingLeft.mpr
    intro X h
    have hz : σ X.val = 0 := by
      by_contra hne
      have hp := P.cartanHermitianForm_positive _ hne
      have he : κ X.val (θ (σ X.val)) = 0 :=
        h ⟨_, ht _ (hr _ X.property)⟩
      rw [P.cartanHermitianForm_eq, complexificationConjugation_involutive,
        he, neg_zero, Complex.zero_re] at hp
      exact lt_irrefl _ hp
    apply Subtype.ext
    have he := complexificationConjugation_involutive g₀ X.val
    rw [hz, map_zero] at he
    exact he.symm
  apply trace_eq_zero_of_bilinForm_skew b hn
  intro X Z
  exact LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 Y.val X.val Z.val

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (Q : GKCoordinates A g) (q : LieSubalgebra ℂ g)
local notation "K" => Q.inclusion.range

/-- A compact complement for ordinary induction, including induction
inside a real Levi. The restrictions of the Killing form to the two
compact tangent algebras are nondegenerate by Cartan positivity. -/
theorem traceCoordinates_of_cartan [IsKilling ℂ 𝔤]
    (hspan : q.toSubmodule ⊔ (K).toSubmodule = ⊤)
    (htr : ∀ X, LinearMap.trace ℂ g (ad ℂ g X) = 0)
    (e : g →ₗ⁅ℂ⁆ 𝔤) (he : Function.Injective e)
    (hk : ∀ X : K, e X.val ∈ P.k)
    (hr : ∀ X : K, ∃ Y : K, e Y.val = σ (e X.val) ∧ (X.val ∈ q → Y.val ∈ q)) :
    Nonempty (TraceCoordinates Q q) := by
  let j := e.comp (K).incl
  let b : LinearMap.BilinForm ℂ (K) := (κ).compl₁₂ j.toLinearMap j.toLinearMap
  have hs : b.IsSymm := ⟨fun X Y ↦ LieModule.traceForm_comm ℂ 𝔤 𝔤 (j X) (j Y)⟩
  have ha (X Y Z : K) : b ⁅X,Y⁆ Z = -b Y ⁅X,Z⁆ := by
    change κ (j ⁅X,Y⁆) (j Z) = -κ (j Y) (j ⁅X,Z⁆)
    rw [j.map_lie, j.map_lie]
    exact LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 (j X) (j Y) (j Z)
  have hn (X Y : K) (h : e Y.val = σ (e X.val)) (hz : b Y X = 0) : X = 0 := by
    apply Subtype.ext
    apply he
    change e X.val = e 0
    rw [map_zero]
    by_contra hne
    have hp := P.cartanHermitianForm_positive _ hne
    change κ (e Y.val) (e X.val) = 0 at hz
    have hθ : θ (e X.val) = e X.val := P.complexificationTheta_fixed (hk X)
    rw [P.cartanHermitianForm_eq, hθ, ← h, hz,
      neg_zero, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  refine traceCoordinates_of_form Q q hspan htr b hs ?_ ha ?_
  · apply hs.isRefl.nondegenerate_iff_separatingLeft.mpr
    intro X hx
    obtain ⟨Y, hy, _⟩ := hr X
    exact hn X Y hy ((hs.eq Y X).trans (hx Y))
  · intro X hx hz
    obtain ⟨Y, hy, hq⟩ := hr X
    exact hn X Y hy (hz Y (hq hx))

end ClassicalFPP.CompactMultiplicity
