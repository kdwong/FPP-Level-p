import AlgebraicFPP.Symplectic.CompactHaar
import AlgebraicFPP.Symplectic.PolarDensity
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Real points of compact subgroups defined by complex Hopf quotients. -/
noncomputable section
open WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule SectionTen ABPTV

variable {A B K : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  (γ : CoordinateConjugation A) (δ : CoordinateConjugation B)
  (p : K →* Points A) (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
  (hs : SeparatingPointFamily fun k ↦ (p k).ofConv)
  (hf : ∀ k, γ.point (p k) = p k) (hall : ∀ u, γ.point u = u → ∃ k, p k = u)
  (r : A →ₐc[ℂ] B) (hr : ∀ x, δ.equiv (r x) = r (γ.equiv x))
  (hsurj : Function.Surjective r) (hB : AlgebraicPointsSeparate B)

local notation "j" => pointPullback r (F := ℂ)

include hc hs hf hall hr hsurj hB in
/-- The points that factor through the quotient form a closed subgroup.
Their induced evaluations separate the quotient algebra. -/
theorem closed_real_subgroup :
    ∃ H : Subgroup K, IsClosed (H : Set K) ∧ ∃ u : H →* Points B,
      (∀ b, Continuous fun k ↦ (u k).ofConv b) ∧
      SeparatingPointFamily (fun k ↦ (u k).ofConv) ∧
      (∀ k, δ.point (u k) = u k) ∧ ∀ k, (j) (u k) = p k.val := by
  classical
  let H := (j).range.comap p
  have hj : Function.Injective (j) := by
    intro u v h
    apply WithConv.ext
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := hsurj b
    exact congrArg (fun z : Points A ↦ z.ofConv a) h
  have hclosed : IsClosed (H : Set K) := by
    have he : (H : Set K) = ⋂ a : A, ⋂ (_ : r a = 0), {k : K | (p k).ofConv a = 0} := by
      ext k
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      change (∃ v : Points B, (j) v = p k) ↔ ∀ a, r a = 0 → (p k).ofConv a = 0
      constructor
      · rintro ⟨v, hv⟩ a ha
        rw [← hv]
        exact (congrArg v.ofConv ha).trans (map_zero _)
      · intro h
        have hk : RingHom.ker r.toAlgHom.toRingHom ≤ RingHom.ker (p k).ofConv.toRingHom :=
          fun {a} ha ↦ h a ha
        refine ⟨toConv (AlgHom.liftOfSurjective r.toAlgHom hsurj (p k).ofConv hk), ?_⟩
        exact WithConv.ext (AlgHom.liftOfSurjective_comp _ _ _ _)
    rw [he]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_eq (hc a) continuous_const
  have ht (k : H) : ∃ v : Points B, (j) v = p k.val := k.property
  choose v hv using ht
  let u : H →* Points B :=
    { toFun := v
      map_one' := hj (by rw [hv, map_one, Subgroup.coe_one, map_one])
      map_mul' := fun a b ↦ hj (by rw [hv, map_mul, hv, hv, Subgroup.coe_mul, map_mul]) }
  have hu (k : H) : (j) (u k) = p k.val := hv k
  refine ⟨H, hclosed, u, ?_, ?_, ?_, hu⟩
  · intro b
    obtain ⟨a, rfl⟩ := hsurj b
    have he (k : H) : (u k).ofConv (r a) = (p k.val).ofConv a :=
      congrArg (fun z : Points A ↦ z.ofConv a) (hu k)
    simp_rw [he]
    exact (hc a).comp continuous_subtype_val
  · have hA : AlgebraicPointsSeparate A := fun a b h ↦ hs a b fun k ↦ h (p k).ofConv
    obtain ⟨y, _, hy, _, hreal, hpos⟩ := exists_positive_compact_integral γ p hc hs hf
    have hsym : (regularForm γ y).IsSymm := by
      constructor
      intro a b
      change conj (y (γ.equiv a * b)) = y (γ.equiv b * a)
      rw [← hreal, γ.map_mul, γ.involutive, mul_comm]
    intro a b hab
    refine quotient_fixed_points_separate hA hB γ δ r hr y hy hsym hpos hsurj a b ?_
    intro w hw
    have hfix : γ.point ((j) w) = (j) w := by
      rw [conjugate_restriction γ δ r hr, hw]
    obtain ⟨k, hk⟩ := hall _ hfix
    let t : H := ⟨k, w, hk.symm⟩
    have he : u t = w := hj ((hu t).trans hk)
    exact he ▸ hab t
  · intro k
    apply hj
    rw [← conjugate_restriction γ δ r hr, hu, hf]

end ClassicalFPP.CompactMultiplicity
