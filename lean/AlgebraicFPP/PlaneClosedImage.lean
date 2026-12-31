import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFiniteDenominator
import AlgebraicFPP.PlaneRemoveDenominator

/-! A homomorphism from a connected complex algebraic group with
trivial kernel on points is a closed immersion. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
variable {A C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
  [Algebra.FiniteType ℂ A] (w : C →ₐc[ℂ] A)

local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
variable (hs : AlgebraicPointsSeparate A)
  (hc : ∀ a : A, a*a = a → a = 0 ∨ a = 1)
  (hw : ∀ p : WithConv (A →ₐ[ℂ] ℂ),
    p.ofConv.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] ℂ)).ofConv → p = 1)

include hs hc hw in
theorem translations_denominator (x : A) :
    ∃ c : C, w c ≠ 0 ∧ ∀ p : G, x * shift p.ofConv (w c) ∈ Set.range w := by
  letI : IsReduced A := isReduced_hopf_overComplex
  letI : IsDomain A := isDomain_of_connected_reduced_finiteType_hopf (K := ℂ) hc
  obtain ⟨T,hT,hx⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
    (R := ℂ) (C := A) x
  letI : Module.Finite ℂ T := hT
  letI := T.instComodule
  obtain ⟨c,hc',hf⟩ := finite_denominator w hw T.subtype.toLinearMap
  refine ⟨c,hc',fun p ↦ ?_⟩
  let u : T := ⟨x,hx⟩
  obtain ⟨z,hz⟩ := hf (atPoint (p⁻¹).ofConv T.instComodule u)
  have he : w z = shift (p⁻¹).ofConv x * w c := by
    rw [hz,← atPoint_natural (p⁻¹).ofConv T.subtype.toLinearMap T.subtype.map_coact u]
    rfl
  refine ⟨shift (restrictPoint w p).ofConv z,?_⟩
  rw [← translate_pull w hs,he,shift_mul hs]
  have hi : shift p.ofConv (shift (p⁻¹).ofConv x) = x := by
    unfold shift
    rw [←atPoint_convMul,mul_inv_cancel,atPoint_convOne]
  rw [hi]

include hs hc hw in
theorem closed_of_kernel : Function.Surjective w := by
  intro x
  obtain ⟨c,hn,h⟩ := translations_denominator w hs hc hw x
  obtain ⟨p,hp⟩ : ∃ p : G, p.ofConv (w c) ≠ 0 := by
    by_contra! h'
    exact hn (hs _ _ (fun q ↦ (h' (toConv q)).trans (map_zero q).symm))
  let d := (p.ofConv (w c))⁻¹ • shift (restrictPoint w p).ofConv c
  have hd : w d = (p.ofConv (w c))⁻¹ • shift p.ofConv (w c) := by
    unfold d
    rw [map_smul,translate_pull w hs]
  apply remove_denominator w hs x d
  · rw [←CoalgHomClass.counit_comp_apply w,hd,map_smul,smul_eq_mul]
    have he : Coalgebra.counit (R := ℂ) (shift p.ofConv (w c)) = p.ofConv (w c) :=
      (regular_atPoint_eval p 1 (w c)).trans (by rw [one_mul])
    rw [he,inv_mul_cancel₀ hp]
  intro q
  obtain ⟨a,ha⟩ := h (q*p)
  refine ⟨(p.ofConv (w c))⁻¹ • a,?_⟩
  rw [map_smul,ha,hd,map_smul,mul_smul_comm]
  unfold shift
  rw [←atPoint_convMul]

#print axioms closed_of_kernel
end ClassicalFPP.ABPTV.InvariantDifferentials
