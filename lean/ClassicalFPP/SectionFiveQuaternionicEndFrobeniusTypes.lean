import ClassicalFPP.LieSurjectiveSection
import ClassicalFPP.SectionFiveQuaternionicRationalLinePrimitive
import ClassicalFPP.SectionFiveDeformation
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.Module

/-! Necessary end types for the original rank-one coefficient.

The homomorphism has the direction supplied by Frobenius reciprocity.
Complete reducibility supplies a section; the two coordinates of its
highest vector give the required alternatives. Draft awaiting examination.
-/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
universe u v

local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "b" => TauCeti.slFinTwoBasis ℂ

private theorem endLineTriple : IsSl2Triple (b 2) (b 0) (b 1) := by
  simpa only [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
    TauCeti.slFinTwoBasis_two] using
    (TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1))

private theorem endLineTriple_spans : endLineTriple.toLieSubalgebra ℂ = ⊤ := by
  simpa only [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
    TauCeti.slFinTwoBasis_two] using
    (TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := ℂ)
      (zero_ne_one : (0 : Fin 2) ≠ 1))

private theorem endLine_primitive_weight_unique
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule a V] [LieModule ℂ a V] [LieModule.IsIrreducible ℂ a V]
    (n : ℕ) (v : V) (Pv : endLineTriple.HasPrimitiveVectorWith v (n : ℂ))
    {μ : ℂ} (w : V) (Pw : endLineTriple.HasPrimitiveVectorWith w μ) : μ = n := by
  obtain ⟨r, hr⟩ := Pw.exists_nat
  have Pr : endLineTriple.HasPrimitiveVectorWith w (r : ℂ) := hr ▸ Pw
  have hv := TauCeti.finrank_eq_of_hasPrimitiveVectorWith_of_eq_top endLineTriple_spans Pv
  have hw := TauCeti.finrank_eq_of_hasPrimitiveVectorWith_of_eq_top endLineTriple_spans Pr
  have hnr : r = n := by omega
  exact hr.trans (congrArg (fun q : ℕ ↦ (q : ℂ)) hnr)

/-- A nonzero homomorphism from the tensor product of the defining line
and an irreducible module of highest weight `n` onto an irreducible module
of highest weight `k` forces `n + 1 = k` or `n = k + 1`.
The raising operator may have any normalization on the defining line. -/
private theorem sl2_defining_tensor_frobenius_types
    [LieRingModule a (ℂ × ℂ)] [LieModule ℂ a (ℂ × ℂ)]
    (c : ℂ)
    (hH : ∀ z : ℂ × ℂ, ⁅b 2, z⁆ = (z.1, -z.2))
    (hE : ∀ z : ℂ × ℂ, ⁅b 0, z⁆ = (c * z.2, 0))
    {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule a V] [LieModule ℂ a V] [LieModule.IsIrreducible ℂ a V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule a W] [LieModule ℂ a W]
    [LieModule.IsIrreducible ℂ a W]
    (n k : ℕ) (v : V) (Pv : endLineTriple.HasPrimitiveVectorWith v (n : ℂ))
    (w : W) (Pw : endLineTriple.HasPrimitiveVectorWith w (k : ℂ))
    (f : ((ℂ × ℂ) ⊗[ℂ] V) →ₗ⁅ℂ,a⁆ W) (hf : f ≠ 0) :
    n + 1 = k ∨ n = k + 1 := by
  have hc : TauCeti.HasInvariantOutsideIrreducible.{u} ℂ a :=
    TauCeti.hasInvariantOutsideIrreducible_of_toLieSubalgebra_eq_top
    (t := endLineTriple) endLineTriple_spans
  obtain ⟨j, hj⟩ := exists_lieModuleHom_rightInverse_of_surjective hc f
    (nonzero_lieModuleHom_to_irreducible_surjective f hf)
  let C : ((ℂ × ℂ) ⊗[ℂ] V) ≃ₗ[ℂ] V × V :=
    (TensorProduct.prodLeft ℂ ℂ ℂ ℂ V).trans
      ((TensorProduct.lid ℂ V).prodCongr (TensorProduct.lid ℂ V))
  have hC (z : ℂ × ℂ) (x : V) : C (z ⊗ₜ[ℂ] x) = (z.1 • x, z.2 • x) := by
    rcases z with ⟨z₁, z₂⟩
    simp [C]
  have hLieC (X : a) (z : ℂ × ℂ) (x : V) :
      C ⁅X, z ⊗ₜ[ℂ] x⁆ =
        (⁅X, z⁆.1 • x + z.1 • ⁅X, x⁆, ⁅X, z⁆.2 • x + z.2 • ⁅X, x⁆) := by
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, hC, Prod.mk_add_mk]
  let t := j w
  let u := (C t).1
  let z := (C t).2
  have ht : t ≠ 0 := by
    intro ht
    exact Pw.ne_zero ((hj w).symm.trans ((congrArg f ht).trans (map_zero f)))
  have htC : t = ((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] u +
      ((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] z := by
    apply C.injective
    simp only [map_add, hC, one_smul, zero_smul, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have htH : ⁅b 2, t⁆ = (k : ℂ) • t := by
    change ⁅b 2, j w⁆ = (k : ℂ) • j w
    rw [← j.map_lie, Pw.lie_h, map_smul]
  have htE : ⁅b 0, t⁆ = 0 := by
    change ⁅b 0, j w⁆ = 0
    rw [← j.map_lie, Pw.lie_e, map_zero]
  have hHpair : (u + ⁅b 2, u⁆, -z + ⁅b 2, z⁆) =
      ((k : ℂ) • u, (k : ℂ) • z) := by
    have he := congrArg C htH
    rw [htC] at he
    simpa only [lie_add, map_add, map_smul, hLieC, hH, hC,
      Prod.fst, Prod.snd, Prod.mk_add_mk, Prod.smul_mk,
      one_smul, zero_smul, neg_one_smul, neg_zero, add_zero, zero_add] using he
  have hEpair : (c • z + ⁅b 0, u⁆, ⁅b 0, z⁆) = (0, 0) := by
    have he := congrArg C htE
    rw [htC] at he
    rw [add_comm (c • z) ⁅b 0, u⁆]
    simpa only [lie_add, map_add, map_smul, map_zero, hLieC, hE, hC,
      Prod.fst, Prod.snd, Prod.mk_add_mk, Prod.smul_mk, Prod.zero_eq_mk,
      mul_zero, mul_one, one_smul, zero_smul, add_zero, zero_add] using he
  by_cases hz : z = 0
  · have hu : u ≠ 0 := by
      intro hu
      apply ht
      simpa only [hu, hz, TensorProduct.tmul_zero, add_zero] using htC
    have Pu : endLineTriple.HasPrimitiveVectorWith u ((k : ℂ) - 1) :=
      { ne_zero := hu
        lie_h := by
          rw [sub_smul, one_smul]
          apply eq_sub_iff_add_eq.mpr
          simpa only [add_comm] using congrArg Prod.fst hHpair
        lie_e := by
          simpa only [hz, smul_zero, zero_add] using congrArg Prod.fst hEpair }
    have hn := endLine_primitive_weight_unique n v Pv u Pu
    have hn' : (n : ℂ) + 1 = k := by
      rw [← hn]
      ring
    exact Or.inl (by exact_mod_cast hn')
  · have Pz : endLineTriple.HasPrimitiveVectorWith z ((k : ℂ) + 1) :=
      { ne_zero := hz
        lie_h := by
          rw [add_smul, one_smul]
          calc
            ⁅b 2, z⁆ = z + (-z + ⁅b 2, z⁆) := by abel
            _ = z + (k : ℂ) • z := congrArg (fun x : V ↦ z + x)
              (congrArg Prod.snd hHpair)
            _ = (k : ℂ) • z + z := add_comm _ _
        lie_e := congrArg Prod.snd hEpair }
    have hn := endLine_primitive_weight_unique n v Pv z Pz
    exact Or.inr (by exact_mod_cast hn.symm)

/-- The defining line carries the original rational differential through
the prescribed long-root tangent homomorphism. -/
def quaternionicCompactLineDefiningLieAction : a →ₗ⁅ℂ⁆ Module.End ℂ (ℂ × ℂ) :=
  letI := quaternionicCompactLineDefining
  (RationalComodule.lieAction (ℂ × ℂ)).comp quaternionicCompactLineTangentHom

theorem quaternionicCompactLineDefiningLieAction_cartan (z : ℂ × ℂ) :
    quaternionicCompactLineDefiningLieAction (b 2) z = (z.1, -z.2) := by
  letI := quaternionicCompactLineDefining
  change TauCeti.Comodule.coactComponent
    (tangentFunctional
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)
      (quaternionicCompactLineTangentHom (b 2))) z = _
  rw [quaternionicCompactLineDefining_differential]
  change symplecticLinePairAction
    ((quaternionicCompactDefiningLieEquiv 1)
      ((quaternionicCompactDefiningLieEquiv 1).symm (minusculeLineLieHom 0 (b 2)))).val z = _
  rw [LieEquiv.apply_symm_apply, minusculeLineLieHom_basis]
  simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    symplecticLinePairAction]

theorem quaternionicCompactLineDefiningLieAction_raising (z : ℂ × ℂ) :
    quaternionicCompactLineDefiningLieAction (b 0) z = (2 * z.2, 0) := by
  letI := quaternionicCompactLineDefining
  change TauCeti.Comodule.coactComponent
    (tangentFunctional
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)
      (quaternionicCompactLineTangentHom (b 0))) z = _
  rw [quaternionicCompactLineDefining_differential]
  change symplecticLinePairAction
    ((quaternionicCompactDefiningLieEquiv 1)
      ((quaternionicCompactDefiningLieEquiv 1).symm (minusculeLineLieHom 0 (b 0)))).val z = _
  rw [LieEquiv.apply_symm_apply, minusculeLineLieHom_basis]
  simp [minusculeLongRoot, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
    symplecticLinePairAction] <;> norm_num

private local instance lineRing : LieRingModule a (ℂ × ℂ) :=
  LieRingModule.compLieHom _ quaternionicCompactLineDefiningLieAction
private local instance lineModule : LieModule ℂ a (ℂ × ℂ) :=
  LieModule.compLieHom _ quaternionicCompactLineDefiningLieAction
private local instance symmetricRing (r : ℕ) : LieRingModule a (Sym[ℂ]^r (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction r)
private local instance symmetricModule (r : ℕ) : LieModule ℂ a (Sym[ℂ]^r (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction r)

/-- The original defining-line tensor has only the two possible end
degrees, for every nonzero Frobenius homomorphism and all degrees including zero. -/
theorem quaternionicCompactLineEnd_frobenius_types (n k : ℕ)
    (f : ((ℂ × ℂ) ⊗[ℂ] (Sym[ℂ]^n (ℂ × ℂ))) →ₗ⁅ℂ,a⁆ (Sym[ℂ]^k (ℂ × ℂ)))
    (hf : f ≠ 0) : n + 1 = k ∨ n = k + 1 := by
  letI : LieModule.IsIrreducible ℂ a (Sym[ℂ]^n (ℂ × ℂ)) :=
    quaternionicCompactLineSymmetric_lieIrreducible n
  letI : LieModule.IsIrreducible ℂ a (Sym[ℂ]^k (ℂ × ℂ)) :=
    quaternionicCompactLineSymmetric_lieIrreducible k
  have hn := quaternionicCompactLineSymmetric_primitive n
  have hk := quaternionicCompactLineSymmetric_primitive k
  exact sl2_defining_tensor_frobenius_types 2
    quaternionicCompactLineDefiningLieAction_cartan quaternionicCompactLineDefiningLieAction_raising
    n k (quaternionicLineComplexHighest n) ⟨hn.1, hn.2.1, hn.2.2⟩
    (quaternionicLineComplexHighest k) ⟨hk.1, hk.2.1, hk.2.2⟩ f hf

/-- With the prescribed sign and degree bound, the defining large-row
factor gives precisely the two additional end types in Proposition 5.3. -/
theorem quaternionicCompactLineEnd_additional_types (n k : ℕ) (ε : ℤ)
    (hk : k ≤ 1) (hε : ε = -1 ∨ ε = 1) (hsign : k = 1 → ε = -1)
    (hdegree : (n : ℤ) ≤ k + ε)
    (f : ((ℂ × ℂ) ⊗[ℂ] (Sym[ℂ]^n (ℂ × ℂ))) →ₗ⁅ℂ,a⁆ (Sym[ℂ]^k (ℂ × ℂ)))
    (hf : f ≠ 0) : (k = 0 ∧ ε = 1 ∧ n = 1) ∨ (k = 1 ∧ n = 0) := by
  have hn : (n : ℤ) = k - 1 ∨ n = k + 1 := by
    rcases quaternionicCompactLineEnd_frobenius_types n k f hf with hn | hn
    · left
      have hn' : (n : ℤ) + 1 = k := by exact_mod_cast hn
      omega
    · exact Or.inr hn
  rcases end_types hk hε hn hdegree with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have he := hsign h.1
    omega

end ClassicalFPP.SectionFive
