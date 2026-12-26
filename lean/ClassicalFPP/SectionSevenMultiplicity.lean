import ClassicalFPP.SectionSevenFibres
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Multiplicity of the exceptional lowest compact type. The calculation
is made on the coefficient space given by compact Frobenius reciprocity. -/

noncomputable section
open scoped Classical
open Module Representation ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {A : Type} [Fintype A] {X V R M : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup R] [Module ℂ R] [AddCommGroup M] [Module ℂ M]
    {G : Type*} [Group G] {l : Fin r → ℕ} {u : V}

/-- The coefficients of the inducing fibre, with simultaneous rotations,
even plane reflections, and the action on the residual spin. The map
embeds the residual spin into the odd spinor at the prescribed paired
weights. A priori the injection need not fill this joint weight space. -/
structure PlaneRestriction (U : EvenRow l u)
    (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X) (e : PairedAxes r A)
    (θ : ℂ) (δ : Representation ℂ G R) (M : Type*) [AddCommGroup M] [Module ℂ M] where
  coefficient : M →ₗ[ℂ] (Fin r → ℤˣ) → (Fin r → ℕ) → V →ₗ[ℂ] X →ₗ[ℂ] R
  faithful : Function.Injective coefficient
  rotations : ∀ t a n, Rotations U F e θ (stringWeight l a n) (coefficient t a n)
  even : ∀ a : Fin r → ℤˣ, (∏ i, a i) = 1 →
    ∃ (P : V ≃ₗ[ℂ] V) (Q : X ≃ₗ[ℂ] X) (D : R ≃ₗ[ℂ] R),
      ∀ t v x, coefficient t a 0 v x = D (coefficient t 1 0 (P v) (Q x))
  embed : R →ₗ[ℂ] X
  injective : Function.Injective embed
  spin : ∀ y, embed y ∈ polarization F e (fun _ ↦ θ) Finset.univ
  equivariant : ∀ t g y,
    coefficient t 1 0 u (embed (δ g y)) = δ g (coefficient t 1 0 u (embed y))

variable {U : EvenRow l u} {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
    {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}

namespace PlaneRestriction
variable (B : PlaneRestriction U F e θ δ M) (hθ : θ*θ = -1) (hl : ∀ i, 2 ≤ l i)

/-- Evaluation on the highest line and on the embedded residual spin. -/
def restriction : M →ₗ[ℂ] IntertwiningMap δ δ where
  toFun t := ⟨(B.coefficient t 1 0 u).comp B.embed, fun g ↦
    LinearMap.ext fun y ↦ B.equivariant t g y⟩
  map_add' t t' := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    change B.coefficient (t+t') 1 0 u (B.embed y) = _ + _
    rw [map_add]
    rfl
  map_smul' z t := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    change B.coefficient (z • t) 1 0 u (B.embed y) = z • _
    rw [map_smul]
    rfl

include hθ hl

theorem positive_orientation {t : M} (ht : t ≠ 0) : B.coefficient t 1 0 ≠ 0 := by
  have h : B.coefficient t ≠ 0 := fun he ↦ ht (B.faithful (he.trans (map_zero _).symm))
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  obtain ⟨n,hn⟩ := Function.ne_iff.mp ha
  change B.coefficient t a n ≠ 0 at hn
  have hne : ∃ v, B.coefficient t a n v ≠ 0 :=
    Classical.byContradiction fun h ↦ hn (LinearMap.ext (not_exists_not.mp h))
  obtain ⟨v,hv⟩ := hne
  obtain ⟨w,v,hv,hv'⟩ := U.component (B.coefficient t a n) hv
  have hne : ∃ x, B.coefficient t a n v x ≠ 0 :=
    Classical.byContradiction fun h ↦ hv' (LinearMap.ext (not_exists_not.mp h))
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s,y,hs,hy,hy'⟩ := polarization.component F e θ hθ _ hx Finset.univ
  obtain ⟨rfl,he,_⟩ := (B.rotations t a n).initial hθ hl hv hs hy hy'
  obtain ⟨P,Q,D,hD⟩ := B.even a he
  intro hz
  apply hy'
  rw [hD, hz]
  simp

/-- The restriction to the initial positive fibre is detected on
the even highest line and the positive paired spin space. -/
theorem highest_detects {t : M} (ht : t ≠ 0) :
    ∃ x ∈ polarization F e (fun _ ↦ θ) Finset.univ, B.coefficient t 1 0 u x ≠ 0 := by
  have h := B.positive_orientation hθ hl ht
  obtain ⟨v,hv⟩ : ∃ v, B.coefficient t 1 0 v ≠ 0 :=
    Classical.byContradiction fun hn ↦ h (LinearMap.ext (not_exists_not.mp hn))
  obtain ⟨w,v,hv,hv'⟩ := U.component (B.coefficient t 1 0) hv
  obtain ⟨x,hx⟩ : ∃ x, B.coefficient t 1 0 v x ≠ 0 :=
    Classical.byContradiction fun hn ↦ hv' (LinearMap.ext (not_exists_not.mp hn))
  obtain ⟨s,y,hs,hy,hy'⟩ := polarization.component F e θ hθ _ hx Finset.univ
  obtain ⟨_,_,h₁,h₂⟩ := (B.rotations t 1 0).initial hθ hl hv hs hy hy'
  have hw : w = highestRow l ∅ := funext fun i ↦ by simpa using h₂ i
  rw [hw, U.highest] at hv
  obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨y,by simpa [h₁] using hy,fun hz ↦ hy' ?_⟩
  rw [map_smul, LinearMap.smul_apply, hz, smul_zero]

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ R]
    (hdim : finrank ℂ R * 2 ^ r = finrank ℂ X)

include B hdim
theorem restriction_injective : Function.Injective B.restriction := by
  let P := polarization F e (fun _ ↦ θ) Finset.univ
  let j := B.embed.codRestrict P B.spin
  have hj : Function.Injective j := fun _ _ he ↦ B.injective (congrArg Subtype.val he)
  have hd : finrank ℂ P = finrank ℂ R := by
    have h := polarization.dimension F e (fun _ ↦ θ) (fun _ ↦ hθ) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, ← hdim] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := j) hd.symm).mp hj
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  by_contra hne
  obtain ⟨x,hx,hn⟩ := B.highest_detects hθ hl hne
  obtain ⟨y,hy⟩ := hsur ⟨x,hx⟩
  have he : B.embed y = x := congrArg Subtype.val hy
  apply hn
  rw [← he]
  exact congrArg (fun f : IntertwiningMap δ δ ↦ f y) ht

theorem multiplicity_one [IsIrreducible δ] [Nontrivial M] : finrank ℂ M = 1 := by
  have hi := B.restriction_injective hθ hl hdim
  let _ := FiniteDimensional.of_injective B.restriction hi
  have h := B.restriction.finrank_le_finrank_of_injective hi
  rw [Representation.IsIrreducible.finrank_intertwiningMap_self] at h
  exact le_antisymm h (finrank_pos (R := ℂ) (M := M))

end PlaneRestriction
end ClassicalFPP.SectionSeven
