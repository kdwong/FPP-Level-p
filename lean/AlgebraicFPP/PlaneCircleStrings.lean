import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePolarizedIdentification
import AlgebraicFPP.PlaneSourceRows
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! The compact restriction of an inducing representation determines the two rows. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}



open WithConv
/-- The simultaneous circle coefficients of the inducing representation.
The group acting on the residual space centralizes all the indicated circles. -/
structure CircleStrings (l : Fin r → ℕ) (rot : Fin r → AlgebraicGroupLieAlgebra ℂ B)
    (d : TauCeti.Comodule ℂ B L) (δ : Representation ℂ G R) where
  pr : (Fin r → ℤˣ) → (Fin r → ℕ) → L →ₗ[ℂ] R
  separate : ∀ y, (∀ a n, pr a n y = 0) → y = 0
  weight : ∀ i a n y, pr a n (rowAction d (tangentFunctional B (rot i)) y) =
    ((2 * stringWeight l a n i : ℤ) : ℂ) • pr a n y
  reverse : ∀ a : Fin r → ℤˣ, (∏ i, a i) = 1 →
    ∃ (g : B →ₐ[ℂ] ℂ) (D : R ≃ₗ[ℂ] R), ∀ y, pr a 0 y = D (pr 1 0 (atPoint g d y))
  residual : ∀ g : G, ∃ k : WithConv (B →ₐ[ℂ] ℂ),
    (∀ i, conjugateTangent k (rot i) = rot i) ∧
    ∀ z, pr 1 0 (atPoint k.ofConv d z) = δ g (pr 1 0 z)

namespace CircleStrings
variable {rot : Fin r → AlgebraicGroupLieAlgebra ℂ B}
    (S : CircleStrings l rot d δ)
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ R]
    (hdim : finrank ℂ R * 2 ^ r = finrank ℂ X)
    (hact : ∀ p, ∃ (P : V ≃ₗ[ℂ] V) (Q : X ≃ₗ[ℂ] X),
      ∀ v x, atPoint p c (b v x) = b (P v) (Q x))
    (ht : ∀ i v x, rowAction c (tangentFunctional B (rot i)) (b v x) =
      b (H i v) x + b v (spinWeightOp F e Complex.I i x))

local notation "W" => polarization F e (fun _ ↦ Complex.I) Finset.univ
local notation "ε" => Representation.trivial ℂ Unit R

include S hdim hact ht in
theorem auxiliary (u : V) :
    ∃ T : PlaneFibre l u F e Complex.I (ε) b H c d,
      T.rotation = (fun i ↦ tangentFunctional B (rot i)) ∧ T.pr = S.pr := by
  have h := polarization.dimension F e (fun _ ↦ Complex.I) (fun _ ↦ Complex.I_mul_I) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, ← hdim] at h
  let f : R ≃ₗ[ℂ] (W) := LinearEquiv.ofFinrankEq _ _
    (Nat.eq_of_mul_eq_mul_right (by positivity) h.symm)
  refine ⟨⟨S.pr,S.separate,_,ht,S.weight,?_,(W).subtype.comp f.toLinearMap,
    (W).subtype_injective.comp f.injective,fun z ↦ (f z).property,?_⟩,rfl,rfl⟩
  · intro a ha
    obtain ⟨p,D,hp⟩ := S.reverse a ha
    obtain ⟨P,Q,he⟩ := hact p
    exact ⟨p,P,Q,D,he,hp⟩
  intro g
  refine ⟨(1 : WithConv (B →ₐ[ℂ] ℂ)).ofConv,fun y ↦ (atPoint_convOne c _).symm,fun z ↦ ?_⟩
  rw [atPoint_convOne]
  rfl

include S hdim hact ht in
theorem rows [IsIrreducible δ] (hl : ∀ i, 2 ≤ l i) (U : EvenRow l u)
    (tor : U.HasTorus H) (hs : Function.Bijective (TensorProduct.lift b))
    (g : letI := c; letI := d; Hom ℂ B M L) (hg : letI := c; letI := d; g ≠ 0) :
    StringRows l (fun i ↦ tangentFunctional B (rot i)) c d := by
  obtain ⟨T,h₁,h₂⟩ := S.auxiliary hdim hact ht u
  have hβ (a : G) : ∃ k : B →ₐ[ℂ] ℂ,
      (∀ i v, rowAction c (T.rotation i) (atPoint k c v) =
        atPoint k c (rowAction c (T.rotation i) v)) ∧
      ∀ z, T.pr 1 0 (atPoint k d z) = δ a (T.pr 1 0 z) := by
    obtain ⟨k,hk,he⟩ := S.residual a
    rw [h₁,h₂]
    refine ⟨k.ofConv,fun i v ↦ ?_,he⟩
    let _ := c
    have hh := lieAction_conjugate_atPoint c k (rot i) v
    rw [hk] at hh
    exact hh
  obtain ⟨T',hT⟩ := T.identify U Complex.I_mul_I hl tor hdim δ hs g hg hβ
  exact .mk u U F e δ hdim H tor b hs.2 T' (fun i ↦ congrFun (hT.trans h₁) i)

#print axioms rows
end CircleStrings
end ClassicalFPP.SectionSeven
