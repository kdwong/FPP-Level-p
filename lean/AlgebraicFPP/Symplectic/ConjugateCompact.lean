import ClassicalFPP.RationalFirstLevel
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.ConjugateComodule
import ClassicalFPP.RationalComoduleProduct

/-! Complex conjugation on the rational compact types. -/

noncomputable section
open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactType

def vectorConjugation (n : ℕ) :
    (Fin n → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin n → ℂ) where
  toFun v i := conj (v i)
  invFun v i := conj (v i)
  left_inv v := funext fun i ↦ Complex.conj_conj (v i)
  right_inv v := funext fun i ↦ Complex.conj_conj (v i)
  map_add' x y := funext fun i ↦ map_add (starRingEnd ℂ) (x i) (y i)
  map_smul' c x := funext fun i ↦ map_mul (starRingEnd ℂ) c (x i)

private def conjugateBasis (n : ℕ) :
    (Fin n → ℂ) ≃ₗ[ℂ] ConjugateSpace (Fin n → ℂ) :=
  (vectorConjugation n).symm.trans (ConjugateSpace.of _)

section
variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem simple_of_conjugation (c : TauCeti.Comodule ℂ B V)
    (d : TauCeti.Comodule ℂ B W) (e : V ≃ₛₗ[starRingEnd ℂ] W)
    (γ : CoordinateConjugation B) (sep : AlgebraicPointsSeparate B)
    (hc : letI := c
          ∀ R : TauCeti.Subcomodule ℂ B V, R = ⊥ ∨ R = ⊤)
    (he : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) v,
      atPoint p.ofConv d (e v) = e (atPoint (γ.point p).ofConv c v)) :
    letI := d
    ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤ := by
  letI := c
  letI := d
  intro S
  let U := S.toSubmodule.comap e.toLinearMap
  have hu (p : B →ₐ[ℂ] ℂ) (v : V) (hv : v ∈ U) : atPoint p c v ∈ U := by
    let q := γ.point (toConv p)
    have h := atPoint_natural q.ofConv S.subtype.toLinearMap S.subtype.map_coact
      (⟨e v, hv⟩ : S)
    have hx : atPoint q.ofConv d (e v) ∈ S := by
      change atPoint q.ofConv d (S.subtype.toLinearMap (⟨e v, hv⟩ : S)) ∈ S
      rw [h]
      exact (atPoint q.ofConv S.instComodule (⟨e v, hv⟩ : S)).property
    rw [he, show γ.point q = toConv p from γ.point_involutive _] at hx
    exact hx
  let R := subcomoduleOfAlgebraicPoints sep c U hu
  rcases hc R with h | h
  · left
    apply bot_unique
    intro w hw
    obtain ⟨v, rfl⟩ := e.surjective w
    have hv : v ∈ R := hw
    rw [h, TauCeti.Subcomodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  right
  apply top_unique
  intro w _
  obtain ⟨v, rfl⟩ := e.surjective w
  have hv : v ∈ R := by
    rw [h]
    exact TauCeti.Subcomodule.mem_top v
  exact hv

end

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]

private theorem transport_conjugate_point (τ : CompactType A₀)
    (γ : CoordinateConjugation (ℂ ⊗[ℝ] A₀)) (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (p : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (v : Fin τ.dim → ℂ) :
    atPoint p.ofConv (transport (conjugateCoaction γ τ.action sep) (conjugateBasis τ.dim))
        (vectorConjugation τ.dim v) =
      vectorConjugation τ.dim (atPoint (γ.point p).ofConv τ.action v) := by
  let b := conjugateBasis τ.dim
  let e := vectorConjugation τ.dim
  let c := conjugateCoaction γ τ.action sep
  letI := c
  letI := transport c b
  have hb (w : Fin τ.dim → ℂ) : b (e w) = ConjugateSpace.of _ w :=
    congrArg (ConjugateSpace.of _) (e.symm_apply_apply w)
  apply b.injective
  have h := atPoint_natural (c := transport c b) (d := c) p.ofConv b.toLinearMap
    (transportHom c b).map_coact (e v)
  change atPoint p.ofConv c (b (e v)) = b (atPoint p.ofConv (transport c b) (e v)) at h
  change b (atPoint p.ofConv (transport c b) (e v)) = b (e (atPoint (γ.point p).ofConv τ.action v))
  rw [← h, hb, hb]
  exact conjugateCoaction_atPoint γ τ.action sep p v

def conjugated (τ : CompactType A₀)
    (γ : CoordinateConjugation (ℂ ⊗[ℝ] A₀)) (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    CompactType A₀ where
  dim := τ.dim
  action := transport (conjugateCoaction γ τ.action sep) (conjugateBasis τ.dim)
  simple := ⟨τ.simple.1, simple_of_conjugation τ.action
    (transport (conjugateCoaction γ τ.action sep) (conjugateBasis τ.dim))
    (vectorConjugation τ.dim) γ sep τ.simple.2 (transport_conjugate_point τ γ sep)⟩

theorem conjugated_atPoint (τ : CompactType A₀)
    (γ : CoordinateConjugation (ℂ ⊗[ℝ] A₀)) (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (p : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (v : Fin τ.dim → ℂ) :
    atPoint p.ofConv (τ.conjugated γ sep).action (vectorConjugation τ.dim v) =
      vectorConjugation τ.dim (atPoint (γ.point p).ofConv τ.action v) :=
  transport_conjugate_point τ γ sep p v

end ClassicalFPP.CompactType
