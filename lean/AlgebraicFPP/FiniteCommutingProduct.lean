import ClassicalFPP.CommutingProductTangent

/-! Products of commuting algebraic homomorphisms and their differentials. -/
noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct DirectSum ComplexConjugate Real
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.WeightLattice
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] {ι : Type}
open CompactFactor Langlands.RealCoveringGroups
local notation "H" => WithConv (B →ₐ[ℂ] ℂ)

/-- A finite family of homomorphisms with mutually commuting
images has a product homomorphism. Its tangent is the sum of
the individual tangent maps. -/
theorem finite_commuting_product (hb : AlgebraicPointsSeparate B)
    (f : ι → A →ₐc[ℂ] B)
    (hc : ∀ i j, ∀ p q : H,
      Commute (pointPullback (F := ℂ) (f i) p) (pointPullback (F := ℂ) (f j) q))
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ r : A →ₐc[ℂ] B,
      (∀ D, coordinateTangentMap r D = ∑ j ∈ s, coordinateTangentMap (f j) D) ∧
      ∀ i, ∀ p q : H, Commute (pointPullback (F := ℂ) r p) (pointPullback (F := ℂ) (f i) q) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨f i,fun D ↦ by rw [Finset.sum_singleton],hc i⟩
  | cons i s hi _ ih =>
    obtain ⟨r,ht,hr⟩ := ih
    have h (p q : H) : Commute (pointPullback (F := ℂ) (f i) p) (pointPullback (F := ℂ) r q) :=
      (hr i q p).symm
    refine ⟨commutingProduct (f i) r hb h,?_,?_⟩
    · intro D
      rw [tangent_commutingProduct,ht,Finset.sum_cons]
    intro j p q
    rw [commutingProduct_point]
    exact (hc i j p q).mul_left (hr j p q)

end ClassicalFPP.WeightLattice
