import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOrders
import AlgebraicFPP.RealDeterminantTwist

/-! Self-equivalence under the determinant for the induced module. -/
noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ClassicalFPP.SectionNine

variable {A l W : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {S : GKCoordinates A l} (R : S.Presentation)
    [AddCommGroup W] [Module ℂ W]

/-- Suppose that a reflection interchanges the two summands of a
restriction of index two. Negating the second summand gives a Lie
intertwiner carrying the compact action to its determinant twist. -/
theorem induced_determinant_symmetry (Z : HC.{0} R.pair)
    (d : R.K →* ℂ) (hd : ∀ k, d k = 1 ∨ d k = -1)
    (r : R.K) (hr : r * r = 1) (hdr : d r = -1)
    (p : Z.obj.V →ₗ[ℂ] W)
    (he : Function.Bijective fun v ↦ (p v,p (Z.obj.compactAction r v)))
    (hk : ∀ k, d k = 1 → ∀ v, p v = 0 → p (Z.obj.compactAction k v) = 0)
    (hl : ∀ x v, p v = 0 → p (Z.obj.lieAction x v) = 0) :
    ∃ T : Twisted d Z.obj.compactAction Z.obj.compactAction,
      ∀ x v, T.e (Z.obj.lieAction x v) = Z.obj.lieAction x (T.e v) := by
  let ρ := Z.obj.compactAction
  obtain ⟨e,er,comm⟩ := TwoComponents.reflection_sign ρ r hr p he
  have hm (k j : R.K) (v : Z.obj.V) : ρ (k*j) v = ρ k (ρ j v) := by
    rw [map_mul]
    rfl
  have hpos (k : R.K) (h : d k = 1) (v : Z.obj.V) : e (ρ k v) = ρ k (e v) := by
    apply comm (ρ k) (hk k h) _ v
    intro w hw
    have h' : d (r*k*r) = 1 := by rw [map_mul,map_mul,h,hdr]; norm_num
    have t := hk (r*k*r) h' (ρ r w) hw
    change p (ρ (r*k*r) (ρ r w)) = 0 at t
    rwa [← hm,mul_assoc (r*k),hr,mul_one,hm] at t
  have htw (k : R.K) (v : Z.obj.V) : e (ρ k v) = d k • ρ k (e v) := by
    rcases hd k with h|h
    · rw [h,one_smul,hpos k h]
    have h' : d (r*k) = 1 := by rw [map_mul,hdr,h]; norm_num
    have hh : ∀ w : Z.obj.V, ρ k w = ρ r (ρ (r*k) w) := by
      intro w
      rw [← hm,← mul_assoc,hr,one_mul]
    rw [h,neg_one_smul,hh v,er,hpos (r*k) h',← hh]
  refine ⟨⟨e,htw⟩,?_⟩
  intro x
  apply comm (Z.obj.lieAction x) (hl x)
  intro v hv
  dsimp only [ρ] at hv ⊢
  rw [Z.obj.isGK.2.1]
  exact hl _ _ hv


open Rows

/-- The residual lists indexed by the two characters of the real
one-dimensional Levi factors. Repetition of an exponent is retained. -/
def residualExponents {N : ℕ} (μ : Fin N → ℕ) (u : Fin (N - column μ 2) → ℝ) (b : ℕ) :
    Multiset ℝ :=
  (Finset.univ.filter fun i ↦ realDegrees μ i = b).val.map u

/-- Uniqueness of the inducing data under determinant twist identifies
the two lists. Their cardinalities give the balance required for the
restriction of orthogonal types. -/
theorem balanced_of_induction (Z : HC.{0} R.pair)
    (d : R.K →* ℂ) (hd : ∀ k, d k = 1 ∨ d k = -1)
    (r : R.K) (hr : r * r = 1) (hdr : d r = -1)
    (p : Z.obj.V →ₗ[ℂ] W)
    (he : Function.Bijective fun v ↦ (p v,p (Z.obj.compactAction r v)))
    (hk : ∀ k, d k = 1 → ∀ v, p v = 0 → p (Z.obj.compactAction k v) = 0)
    (hl : ∀ x v, p v = 0 → p (Z.obj.lieAction x v) = 0)
    {N : ℕ} {μ : Fin N → ℕ} (hm : Admissible N μ) (u : Fin (N - column μ 2) → ℝ)
    (huniq : ∀ T : Twisted d Z.obj.compactAction Z.obj.compactAction,
      (∀ x v, T.e (Z.obj.lieAction x v) = Z.obj.lieAction x (T.e v)) →
      residualExponents μ u 0 = residualExponents μ u 1) :
    evenCount μ = oddCount μ := by
  obtain ⟨T,hT⟩ := induced_determinant_symmetry R Z d hd r hr hdr p he hk hl
  have h := congrArg Multiset.card (huniq T hT)
  simp only [residualExponents,Multiset.card_map] at h
  rw [← realDegrees_even hm,← realDegrees_odd hm]
  exact h

end ClassicalFPP.SectionNine
