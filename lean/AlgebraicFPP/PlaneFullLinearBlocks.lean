import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLinearPlanes
import AlgebraicFPP.PlaneCollectedGrading
import AlgebraicFPP.PlanePositiveBlocks

/-! The full linear hypotheses on the positive planes of an exceptional ray. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable {F : SplitMatrices P r J}



open OrthogonalPlanes PairedLines PlaneRotation
variable {R : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
    (S : Signed R Θ 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    {a : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
    [pM : (splitLevi P (F.H a.val)).Presentation]
    (Z : Representations.{0} (splitLevi P (F.H a.val)))

local notation "y" => SignedOrder.line x (moving l x h)

def FullLinearBlocks (a : Grade r)
    [pM : (splitLevi P (F.H a.val)).Presentation]
    (Z : Representations.{0} (splitLevi P (F.H a.val)))
    (l : Fin r → ℕ) (x : Fin r → ℝ) (h : ℝ) : Prop :=
  ∀ t : Ray, ∀ d : Grade r, Dominant (SignedOrder.line x (moving l x h) t) d →
    Sorts x (moving l x h) t d a → PositiveCollision (SignedOrder.line x (moving l x h) t) →
    ∃ n : ℕ, ∃ b : Fin n ↪ Fin r, (∀ i, i ∈ Set.range b ↔ 0 < x i) ∧
      LinearPlanes S c Z b (SignedOrder.line x (moving l x h) t) (face x a) l d

theorem support_ray {n : ℕ} (b : Fin n ↪ Fin r) (hb : ∀ i, i ∈ Set.range b ↔ 0 < x i)
    (p : Planes m l x h) (t : Ray) (a : Grade r) :
    (∀ i, i ∈ Set.range b ↔ 0 < y t i) ∧ (∀ i, i ∉ Set.range b → face x a i = 0) ∧
      (∀ i, a.val (b i) = face x a (b i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have he : y t i = 0 ↔ x i = 0 := zero_constant p t (some (.inl i))
    rw [hb i]
    exact ⟨fun ht ↦ (line_nonneg p t i).lt_of_ne (fun h₀ ↦ ht.ne' (he.mp h₀.symm)),
      fun ht ↦ (p.nonneg i).lt_of_ne (fun h₀ ↦ ht.ne' (he.mpr h₀.symm))⟩
  · intro i hi
    have ho := (p.nonneg i).antisymm' (le_of_not_gt (mt (hb i).mpr hi))
    exact if_pos ho
  intro i
  exact (if_neg ((hb _).mp (Set.mem_range_self i)).ne').symm

#print axioms support_ray
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
