import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFirstCoefficient
import AlgebraicFPP.PlaneLeadingDetection
import ClassicalFPP.SectionSevenEvaluation

/-! Compact detection from the restrictions to the stabilizer of the planes. -/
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

variable {r : ℕ} {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {A K M L Y : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup Y] [Module ℂ Y]
  {α : Representation ℂ K A} {μ : Representation ℂ K M} {τ : Representation ℂ K Y}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}

/-- The two compact representations, the raising projection, the compact
Levi actions on the source and the fibre, and the split covector. -/
inductive CompactPlaneRows (l : Fin r → ℕ) (I : Finset (Fin r)) (j : Fin r)
    (α : Representation ℂ K A) (μ : Representation ℂ K M)
    (τ : Representation ℂ K Y) (ζ : Dual ℂ A)
    (c : TauCeti.Comodule ℂ B M) (d : TauCeti.Comodule ℂ B L) : Prop where
  | mk {D G R H E V X W : Type} [Group G] [Group H] [Fintype D]
      [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
      [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup E] [Module ℂ E]
      (u : V) (U : EvenRow l u) (F : CliffordAlgebra (form D) →ₐ[ℂ] End ℂ X)
      (e : PairedAxes r D) (θ : ℂ) (square : θ * θ = -1)
      (β : Representation ℂ G R) [IsIrreducible β]
      (dim : finrank ℂ R * 2 ^ r = finrank ℂ X)
      {p : H →* K} (σ : Representation ℂ K (W ⊗[ℂ] X))
      (C : Contraction p α.dual μ.dual σ E (D → ℂ) V X)
      (P : PlaneContraction C F e θ u I j ζ)
      (target : σ.Equiv τ.dual)
      (torus : Fin r → End ℂ V)
      (eigen : U.HasTorus torus)
      (basis : V →ₗ[ℂ] X →ₗ[ℂ] M)
      (hp : RowPairing C.rows.toLinearEquiv basis torus (spinWeightOp F e θ))
      (T : PlaneFibre l u F e θ β basis torus c d) :
      CompactPlaneRows l I j α μ τ ζ c d
  | leading {D G R V X : Type} [Group G] [Fintype D]
      [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
      [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      [AddCommGroup V] [Module ℂ V]
      (u : V) (U : EvenRow l u) (F : CliffordAlgebra (form D) →ₐ[ℂ] End ℂ X)
      (e : PairedAxes r D) (β : Representation ℂ G R) [IsIrreducible β]
      (dim : finrank ℂ R * 2 ^ r = finrank ℂ X)
      (torus : Fin r → End ℂ V) (eigen : U.HasTorus torus)
      (basis : V →ₗ[ℂ] X →ₗ[ℂ] M) (span : Function.Surjective (TensorProduct.lift basis))
      (T : PlaneFibre l u F e Complex.I β basis torus c d)
      (φ : Dual ℂ M)
      (weight : ∀ i v, φ (rowAction c (T.rotation i) v) = ((2*(l i:ℤ):ℤ):ℂ) * φ v)
      (proj : j ∈ I → LeadingTerm.Projected α μ τ ζ φ) :
      CompactPlaneRows l I j α μ τ ζ c d

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ K Z}
  {C : Restriction α ρ}

theorem CompactPlaneRows.test
    (R : CompactPlaneRows l I j α μ τ C.ζ c d)
    (q : C.F →ₗ[ℂ] L)
    (p : letI := c; letI := d; μ.IntertwiningMap ρ →ₗ[ℂ] Hom ℂ B M L)
    (hi : Function.Injective p)
    (he : letI := c; letI := d; ∀ m x, p m x = q (C.ev (m x))) :
    PlaneTest l I j C μ τ := by
  let _ := c
  let _ := d
  cases R with
  | leading u U F e β dim torus eigen basis span T φ weight proj =>
    refine PlaneTest.leading φ ?_ ?_ ?_
    · intro hl m hm
      let : Nontrivial (μ.IntertwiningMap ρ) := ⟨m,0,hm⟩
      exact (T.on_copies U eigen span p hi).multiplicity_one Complex.I_mul_I hl dim
    · intro hl m hm
      obtain ⟨f,hf⟩ := T.first_coefficient U Complex.I_mul_I hl eigen dim span φ weight (p m)
        (fun h ↦ hm (hi (h.trans p.map_zero.symm)))
      refine ⟨f.comp ((T.pr 1 0).comp q),fun v ↦ ?_⟩
      rw [hf,he]
      rfl
    · intro hj
      obtain ⟨z,hz,hn⟩ := proj hj
      have heq (w : M ⊗[ℂ] A) :
          TensorProduct.lift (C.ζ.smulRight φ) (TensorProduct.comm ℂ M A w) =
            C.ζ (LeadingTerm.coefficient φ w) := by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add,hx,hy]
        | tmul v x =>
          rw [TensorProduct.comm_tmul,TensorProduct.lift.tmul,LinearMap.smulRight_apply,
            LinearMap.smul_apply,LeadingTerm.on_pure,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
      exact ⟨_,hz,(heq z).symm ▸ hn⟩
  | mk u U F e θ square β dim σ D P target torus eigen basis hp T =>
    exact PlaneTest.of_pairing u U F e θ square β dim (T.on_copies U eigen hp.spans p hi)
      σ D P target torus eigen ((T.pr 1 0).comp q).dualMap basis (by
        intro m f v s
        change f (T.pr 1 0 (q (C.ev (m (basis v s))))) = f (T.pr 1 0 (p m (basis v s)))
        rw [he]) hp

#print axioms CompactPlaneRows.test
end ClassicalFPP.SectionSeven
