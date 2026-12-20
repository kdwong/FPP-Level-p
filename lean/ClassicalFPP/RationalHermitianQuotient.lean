import ClassicalFPP.HermitianQuotient
import ClassicalFPP.CoordinateConjugation
import ClassicalFPP.RationalPointSeparation

set_option maxHeartbeats 400000

noncomputable section

open TauCeti.Comodule WithConv
open scoped ComplexConjugate

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

private theorem quotientForm_balance
    (γ : CoordinateConjugation B) (c : TauCeti.Comodule ℂ B V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hinv : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x y,
      b (atPoint (γ.point p).ofConv c x) (atPoint p.ofConv c y) = b x y)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : V) :
    b x (atPoint p.ofConv c y) = b (atPoint (γ.point p⁻¹).ofConv c x) y := by
  have h := hinv p (atPoint (γ.point p⁻¹).ofConv c x) y
  rw [γ.point_inv, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h
  simpa only [γ.point_inv] using h

variable (γ : CoordinateConjugation B) (c : TauCeti.Comodule ℂ B V)
  (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (S : Submodule ℂ V)
  (d : TauCeti.Comodule ℂ B (V ⧸ S)) (hS : IsCompl S (S.orthogonalBilin b))
  (hquot : ∀ (p : B →ₐ[ℂ] ℂ) v, atPoint p d (S.mkQ v) = S.mkQ (atPoint p c v))
  (hinv : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x y,
    b (atPoint (γ.point p).ofConv c x) (atPoint p.ofConv c y) = b x y)

include hquot hinv

/-- The ORIGINAL orthogonal section commutes with every algebraic point. -/
theorem hermitianQuotientSection_atPoint (p : B →ₐ[ℂ] ℂ) (q : V ⧸ S) :
    atPoint p c (hermitianQuotientSection b S hS q) =
      hermitianQuotientSection b S hS (atPoint p d q) := by
  let p₀ : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  let sectionMap := hermitianQuotientSection b S hS
  have hm : atPoint p c (sectionMap q) ∈ S.orthogonalBilin b := by
    intro v hv
    let v' := atPoint (γ.point p₀⁻¹).ofConv c v
    have hpv : S.mkQ v = 0 := by
      apply LinearMap.mem_ker.mp
      simpa only [Submodule.ker_mkQ] using hv
    have hpv' : S.mkQ v' = 0 := by
      change S.mkQ (atPoint (γ.point p₀⁻¹).ofConv c v) = 0
      rw [← hquot (γ.point p₀⁻¹).ofConv v, hpv, map_zero]
    have hv' : v' ∈ S := by
      rw [← Submodule.ker_mkQ S, LinearMap.mem_ker]
      exact hpv'
    exact (quotientForm_balance γ c b hinv p₀ v (sectionMap q)).trans
      (hermitianQuotientSection_mem b S hS q v' hv')
  have hp : S.mkQ (atPoint p c (sectionMap q)) = atPoint p d q :=
    (hquot p (sectionMap q)).symm.trans
      (congrArg (atPoint p d) (hermitianQuotientSection_mkQ b S hS q))
  have hs : sectionMap (S.mkQ (atPoint p c (sectionMap q))) =
      atPoint p c (sectionMap q) :=
    congrArg Subtype.val (Submodule.quotientEquivOfIsCompl_apply_mk_right
      (p := S) (q := S.orthogonalBilin b) hS ⟨atPoint p c (sectionMap q), hm⟩)
  exact hs.symm.trans (congrArg sectionMap hp)

/-- Density of algebraic points proves rational equivariance of that SAME section. -/
theorem hermitianQuotientSection_colinear (hB : AlgebraicPointsSeparate B) :
    (hermitianQuotientSection b S hS).rTensor B ∘ₗ d.coact =
      c.coact ∘ₗ hermitianQuotientSection b S hS := by
  apply colinear_of_algebraicPoints hB
  intro p q
  exact (hermitianQuotientSection_atPoint γ c b S d hS hquot hinv p q).symm

/-- The ORIGINAL quotient form inherits the original coordinate-conjugation
invariance, rather than an independently chosen invariant normalization. -/
theorem hermitianQuotientForm_invariant
    (p : WithConv (B →ₐ[ℂ] ℂ)) (q r : V ⧸ S) :
    hermitianQuotientForm b S hS
        (atPoint (γ.point p).ofConv d q) (atPoint p.ofConv d r) =
      hermitianQuotientForm b S hS q r := by
  change b (hermitianQuotientSection b S hS (atPoint (γ.point p).ofConv d q))
    (hermitianQuotientSection b S hS (atPoint p.ofConv d r)) = _
  rw [← hermitianQuotientSection_atPoint γ c b S d hS hquot hinv (γ.point p).ofConv q,
    ← hermitianQuotientSection_atPoint γ c b S d hS hquot hinv p.ofConv r]
  exact hinv p _ _

end ClassicalFPP.RationalComodule

