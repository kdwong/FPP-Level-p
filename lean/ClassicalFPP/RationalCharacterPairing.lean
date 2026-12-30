import ClassicalFPP.CharacterLinePairing
import ClassicalFPP.RationalCompactForms

/-! The multiplicity-one argument for rational coactions, using a
separating family of compact points. -/
noncomputable section
open Representation WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.RationalComodule

variable {A K F V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V]

theorem proportional_on_rational_character
    (ε : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hc : ∀ a : A, Continuous fun k ↦ (ε k).ofConv a)
    (τ : TauCeti.Comodule ℂ A F) (ρ : TauCeti.Comodule ℂ A V)
    (hτ : Module.finrank ℂ F = 1)
    (hs : letI := τ
      Nontrivial F ∧ ∀ S : TauCeti.Subcomodule ℂ A F, S = ⊥ ∨ S = ⊤)
    (b f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ k x y, b (atPoint (ε k).ofConv ρ x) (atPoint (ε k).ofConv ρ y) = b x y)
    (hf : ∀ k x y, f (atPoint (ε k).ofConv ρ x) (atPoint (ε k).ofConv ρ y) = f x y) :
    letI := τ
    letI := ρ
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A F V) = 1 →
    ∀ (j : TauCeti.Comodule.Hom ℂ A F V) (z : F), (∃ w, f (j z) w ≠ 0) →
      ∃ c : ℂ, ∀ y, b (j z) y = c * f (j z) y := by
  let := τ
  let := ρ
  intro hm j z hn
  let δ : Representation ℂ K F := (pointRepresentation τ).comp ε
  let σ : Representation ℂ K V := (pointRepresentation ρ).comp ε
  let : IsIrreducible δ := restriction_irreducible ε hε τ hs
  let : IsSemisimpleRepresentation σ := restriction_semisimple ε hε
    (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hε) ρ
  let e := restrictionHomEquiv ε hε τ ρ
  have hdim : Module.finrank ℂ (δ.IntertwiningMap σ) = 1 := e.finrank_eq.symm.trans hm
  obtain ⟨p,hp,hi,hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc τ
  exact proportional_on_character δ σ hτ hdim p hp hpos hi (e j) z b f hb hf hn

end ClassicalFPP.RationalComodule
