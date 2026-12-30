import AlgebraicFPP.UnitaryLoweringBrackets
import AlgebraicFPP.UnitaryAngularByUnits

/-! The determinant character on the compact Levi algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
variable {s : ℂ} {a : UniversalEnvelopingAlgebra ℂ Q.levi} {b b' : Fin d.length → Bool}

/-- On the compact Levi the commutator character of the lowering
determinant is the difference of the two angular characters. -/
theorem lowering_compact_character
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    (hs : s*s = 1)
    (hm : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))))
    (ha : IsDeterminant (Q.loweringEntries k s) a)
    (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2)
    (ho' : (((d.orient b').block k).orientationOffset : ℂ) * s = -(1/2))
    (he : ∀ l, l ≠ k → b l = b' l) (x : Q.levi) (hx : ∃ J, Q.leviPair.inclusion J = x) :
    ⁅ιₐ x.val,Q.leviToAmbient a⁆ =
      ((d.orient b').angularTrace 0 (C.lie x.val) -
        (d.orient b).angularTrace 0 (C.lie x.val)) • Q.leviToAmbient a := by
  let α := ((d.orient b').angularTrace 0 - (d.orient b).angularTrace 0).comp
    (C.lie.toLieHom.comp Q.levi.incl).toLinearMap
  let ρ := (LieAlgebra.ad ℂ (Uₐ)).comp ((ιₐ).comp Q.levi.incl)
  let D₀ := Q.leviToAmbient a
  let U := LinearMap.ker (ρ.toLinearMap.flip D₀ - α.smulRight D₀)
  have hu (y : Q.levi) : y ∈ U ↔ ⁅ιₐ y.val,Q.leviToAmbient a⁆ =
      ((d.orient b').angularTrace 0 (C.lie y.val) -
        (d.orient b).angularTrace 0 (C.lie y.val)) • Q.leviToAmbient a := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  obtain ⟨h₁,h₂⟩ := Q.lowering_brackets k hs ha
  apply (hu x).mp
  refine Q.compact_of_units k hb hs U ?_ ?_ ?_ x hx
  · intro i j
    rw [hu,h₁,Q.oriented_definite_weight k b' hs,Q.oriented_definite_weight k b hs,ho,ho']
    by_cases hij : i = j
    · rw [if_pos hij,if_pos hij,if_pos hij,show (d.leviContent k : ℂ) + -(1/2) -
        ((d.leviContent k : ℂ) + 1/2) = -1 by ring,neg_one_smul]
    simp [hij]
  · intro i j
    have hn : (-s)*(-s) = 1 := by rw [neg_mul_neg,hs]
    rw [hu,h₂,Q.oriented_definite_weight k b' hn,Q.oriented_definite_weight k b hn,
      mul_neg,mul_neg,ho,ho']
    by_cases hij : i = j
    · simp only [if_pos hij,neg_neg]
      rw [show (d.leviContent k : ℂ) + 1/2 - ((d.leviContent k : ℂ) + -(1/2)) = 1 by ring,one_smul]
    simp [hij]
  intro y _ hy
  rw [hu,Q.lowering_off k hm y.val hy,Q.oriented_angular_split,Q.oriented_angular_split]
  have h := angular_off d Q.order k (Q.splitCoordinates y.val) (fun i j hj ↦ hy i j (.inr hj))
    (fun l ↦ (((d.orient b').block l).orientationOffset : ℂ))
    (fun l ↦ (((d.orient b).block l).orientationOffset : ℂ)) (by
      intro l hl
      simp only [UnitaryBlockDatum.orient,he l hl])
  rw [h,sub_self,zero_smul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
