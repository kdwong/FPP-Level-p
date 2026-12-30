import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactTensor

/-! Irreducibility of the actual compact inducing coefficient and surjectivity onto it. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private theorem subcomodule_eq_bot_or_top_of_coordinates
    {A V₀ W₀ G₀ : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [Group G₀]
    (c : TauCeti.Comodule ℂ A V₀) (σ : Representation ℂ G₀ W₀)
    [Representation.IsIrreducible σ] (e : V₀ ≃ₗ[ℂ] W₀)
    (p : G₀ → (A →ₐ[ℂ] ℂ))
    (he : ∀ g v, e (atPoint (p g) c v) = σ g (e v)) :
    letI := c
    ∀ S : TauCeti.Subcomodule ℂ A V₀, S = ⊥ ∨ S = ⊤ := by
  letI := c
  intro S
  let T : Subrepresentation σ :=
    ⟨S.toSubmodule.map e.toLinearMap, by
      intro g w hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨atPoint (p g) c v, S.rid_lTensor_coact_mem (p g).toLinearMap hv, he g v⟩⟩
  rcases eq_bot_or_eq_top T with h | h
  · left
    have hm : S.toSubmodule.map e.toLinearMap = ⊥ :=
      congrArg Subrepresentation.toSubmodule h
    have hs : S.toSubmodule = ⊥ := (Submodule.map_eq_bot_iff (e := e)).mp hm
    exact TauCeti.Subcomodule.ext (fun v ↦ by change v ∈ S.toSubmodule ↔ v ∈ (⊥ : Submodule ℂ V₀); rw [hs])
  · right
    have hm : S.toSubmodule.map e.toLinearMap = ⊤ :=
      congrArg Subrepresentation.toSubmodule h
    have hs : S.toSubmodule = ⊤ := (Submodule.map_eq_top_iff (e := e)).mp hm
    exact TauCeti.Subcomodule.ext (fun v ↦ by change v ∈ S.toSubmodule ↔ v ∈ (⊤ : Submodule ℂ V₀); rw [hs])

private theorem hom_surjective_of_subcomodule_simple
    {A V₀ W₀ : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
    (c₀ : TauCeti.Comodule ℂ A V₀) (c₁ : TauCeti.Comodule ℂ A W₀)
    (hs : letI := c₁; ∀ S : TauCeti.Subcomodule ℂ A W₀, S = ⊥ ∨ S = ⊤) :
    letI := c₀
    letI := c₁
    ∀ f : TauCeti.Comodule.Hom ℂ A V₀ W₀, f ≠ 0 → Function.Surjective f := by
  letI := c₀
  letI := c₁
  intro f hf
  rcases hs f.range with h | h
  · exfalso
    apply hf
    apply TauCeti.Comodule.Hom.ext
    intro v
    have hv := TauCeti.Comodule.Hom.mem_range_self f v
    rw [h] at hv
    exact hv
  · intro z
    exact TauCeti.Comodule.Hom.mem_range.mp
      (h.symm ▸ (show z ∈ (⊤ : TauCeti.Subcomodule ℂ A W₀) from trivial))

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (lam : Fin s → ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "C" => quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
local notation "W" => (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ))

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- Every rational subrepresentation of the full actual compact
inducing group in the finite coefficient is zero or the whole coefficient. -/
theorem quaternionicResidualOrdinarySymmetricCoefficient_subcomodule_simple :
    letI := (Z).coaction
    ∀ S : TauCeti.Subcomodule ℂ B (Z).V, S = ⊥ ∨ S = ⊤ := by
  letI := quaternionicResidualCompactCoefficient_irreducible (m := m) lam (fun _ ↦ 0)
  exact subcomodule_eq_bot_or_top_of_coordinates (W₀ := W) (Z).coaction
    (quaternionicResidualCompactCoefficient (m := m) lam (fun _ ↦ 0)) C
    (quaternionicResidualOrdinaryOriginalCompactEval s m)
    (quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atOriginalCompact s m lam (fun _ ↦ 0))

/-- Every nonzero rational compact intertwiner onto the actual inducing
coefficient is surjective, for the full actual compact centralizer. -/
theorem quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V) :
    letI := c
    letI := (Z).coaction
    ∀ f : TauCeti.Comodule.Hom ℂ B V (Z).V, f ≠ 0 → Function.Surjective f :=
  hom_surjective_of_subcomodule_simple c (Z).coaction
    (quaternionicResidualOrdinarySymmetricCoefficient_subcomodule_simple s m lam)

end ClassicalFPP.SectionFive
