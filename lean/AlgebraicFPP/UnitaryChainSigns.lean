import ClassicalFPP.SectionThreeUnitary

/-! The unitary sign assertions for Sections 6 through 8. -/
noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
namespace ClassicalFPP
namespace UnitarySignatureContext
open UnitaryBlockDatum

universe u
variable {A g : Type u} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- The assertions used to separate signed chains. These refer only to
the selected module, the prescribed lowest type and the given form. -/
structure ChainSigns : Prop where
  balanced : ∀ {d : UnitaryBlockDatum p q}
    {H : (F.representation d).InvariantHermitianForm F.conjugation}
    {a : Fin d.length} {r : Bool}, d.IsValid → F.Normalized d H →
    Fits (d.block a) r → d.Free a a r →
    (∀ i, 1 / 2 < (d.block a).exponent i) → F.AtEnds d H a a r
  crossing : ∀ {d : UnitaryBlockDatum p q}
    {H : (F.representation d).InvariantHermitianForm F.conjugation}
    {a b : Fin d.length} {r : Bool}, d.IsValid → d.IsFundamental → F.Normalized d H →
    ∀ {ℓ h : ℝ}, d.AvoidsGap ℓ h → (∀ k, (d.block k).content ≤ ℓ) →
    a ≤ b → d.Reaches a h → d.Flat a b r → d.Free a b r →
    (∀ k, a < k → k ≤ b → ¬ d.Reaches k h) → F.AtEnds d H a b r
  fundamental : F.FundamentalGapStatement
  pieri : ∀ μ : UnitaryWeight p q, μ.IsDominantIntegral → ∀ ε i j,
    μ.DirectionalStrict ε i j → F.IsDirectionalNeighbor μ (μ.shift ε i j) ε
  duality : ∀ d : UnitaryBlockDatum p q, d.IsValid → ∀ H, F.Normalized d H →
    ∃ H', F.Normalized d.dual H' ∧
      ∀ μ h v, v ∈ F.weightSpace d.dual (contragredient μ) h →
        ∃ hμ, ∃ w ∈ F.weightSpace d μ hμ, (H.toForm w w).re = (H'.toForm v v).re

variable {F}

theorem UnitaryInputs.toChainSigns (L : F.UnitaryInputs) : F.ChainSigns :=
  by
    refine ⟨?_,?_,L.fundamental,L.pieri,L.duality⟩
    · intro d H a r hd hn fit free all
      exact L.balanced hd hn fit free all
    intro d H a b r hd hc hn ℓ h gap low ab hit flat free stop
    exact L.crossing hd hc hn gap low ab hit flat free stop

end UnitarySignatureContext

end ClassicalFPP
