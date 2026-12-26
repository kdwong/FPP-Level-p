import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.LeviCompactTypeCorestriction

/-! Descent of a compact type occurring in the pullback of an
algebraic Levi module. Its coordinate algebra over the complex
numbers need not be given as a scalar extension. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open private ClassicalFPP.comodule_eq_of_injective_map
  ClassicalFPP.compactType_eq_of_action_eq from ClassicalFPP.CompactTypeDescent

variable {B A₂ U : Type} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [AddCommGroup U] [Module ℂ U]

/-- Regard a Levi type as a compact type of the covering group. -/
def liftedType (φ : B →ₗc[ℂ] (ℂ ⊗[ℝ] A₂)) (hφ : Function.Injective φ)
    (τ : LeviCompactType B) : CompactType A₂ :=
  let T := τ.corestrict φ hφ
  ⟨T.dim,T.action,T.simple⟩

/-- The subspace cut out by an occurring type on the covering
group is already a subcomodule over the original algebra. -/
theorem levi_type_descends (φ : B →ₗc[ℂ] (ℂ ⊗[ℝ] A₂)) (hφ : Function.Injective φ)
    (c : TauCeti.Comodule ℂ B U) (σ : CompactType A₂)
    (hσ : σ.Occurs (corestrictRationalComodule φ c)) :
    ∃ τ : LeviCompactType B, τ.Occurs c ∧ liftedType φ hφ τ = σ := by
  let _ := c
  let _ := corestrictRationalComodule φ c
  let _ := σ.action
  obtain ⟨f, hf⟩ := hσ
  let fl := f.toLinearMap
  have hfl := simple_hom_injective σ.action (corestrictRationalComodule φ c) σ.simple.2 f hf
  have hfc := f.map_coact
  let S := f.range
  let T := (corestrictSubcomoduleOrderIso φ hφ c).symm S
  let l : (Fin σ.dim → ℂ) →ₗ[ℂ] T :=
    fl.codRestrict T.toSubmodule (fun v => f.mem_range_self v)
  have hl : Function.Bijective l := by
    constructor
    · intro u v h
      exact hfl (congrArg Subtype.val h)
    · intro t
      have ht : t.val ∈ S := t.property
      obtain ⟨v, hv⟩ := Hom.mem_range.mp ht
      exact ⟨v, Subtype.ext hv⟩
  let e := LinearEquiv.ofBijective l hl
  let d := transport T.instComodule e
  let _ := d
  let g := T.subtype.comp (transportHom T.instComodule e)
  have hg : g.toLinearMap = fl := rfl
  let _ := corestrictRationalComodule φ d
  let gu := corestrictHom φ g
  have hgu := gu.map_coact
  have hd : corestrictRationalComodule φ d = σ.action :=
    ClassicalFPP.comodule_eq_of_injective_map _ _ (corestrictRationalComodule φ c) fl hfl
      (by simpa only [gu, corestrictHom_toLinearMap, hg, LinearMap.rTensor_def] using hgu) hfc
  have hs : ∀ R : TauCeti.Subcomodule ℂ (B) (Fin σ.dim → ℂ),
      R = ⊥ ∨ R = ⊤ := by
    let E := corestrictSubcomoduleOrderIso φ hφ d
    have hu : letI := corestrictRationalComodule φ d
        ∀ R : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₂) (Fin σ.dim → ℂ), R = ⊥ ∨ R = ⊤ := by
      rw [hd]
      exact σ.simple.2
    intro R
    rcases hu (E R) with h | h
    · left
      apply E.injective
      simpa only [E.map_bot] using h
    · right
      apply E.injective
      simpa only [E.map_top] using h
  let τ : LeviCompactType B := ⟨σ.dim, d, σ.simple.1, hs⟩
  refine ⟨τ, ⟨g, by simpa only [hg] using hf⟩, ?_⟩
  exact ClassicalFPP.compactType_eq_of_action_eq σ (corestrictRationalComodule φ d)
    (τ.corestrict φ hφ).simple hd

end ClassicalFPP.SectionSeven
