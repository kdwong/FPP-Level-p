import ClassicalFPP.SplitSymplecticEndSignedCoefficient
import ClassicalFPP.SectionFourTrivialAlgebraicFactors

/-! The symplectic end scalar determined by a source-normalized intertwiner.

The analytic existence of the normalized Knapp--Stein operator is separate.
Here the sole operator identity used is its consequence on the canonical
target inclusion.  The identity of that inclusion with the actual compact
type must be established for the original induced representation. -/

noncomputable section

open ClassicalFPP.SplitSymplecticEnd Representation

set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I H S : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup S] [Module ℂ S]

/-- Suppose that the canonical target inclusion is obtained by applying the
noncompact Lie action to the source inclusion, with coefficient `x + card I`.
If a source-normalized operator intertwines that action with the *negative*
of the action at parameter `-x` on this inclusion, then its target scalar is
the ratio of Lemma 3.7. This negative sign records the chosen Weyl
identification of the opposite parabolic. The complementary Lie
representation is arbitrary. -/
theorem symplectic_end_normalized_scalar_of_intertwining
    (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γplus Γminus : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (ε : S →ₗ[ℂ] H) (T j : (I → ℂ) →ₗ[ℂ] S)
    (x : ℂ) (h : H) (hh : h ≠ 0)
    (hPminus : ∀ (Y : endLineStabilizer i) (s : S),
      ε (Γminus ⟨Y.val, Y.property.1⟩ s) =
        endNormalizedInducingAction i σ (-x) Y (ε s))
    (hKminus : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γminus ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hT : ε.comp T = endSourceEvaluation i h)
    (hj : ε.comp j = endSourceEvaluation i h)
    (hraise : ∀ v, endTargetAmbientAction Γplus T v =
      (x + (Fintype.card I : ℂ)) • j v)
    (A : S →ₗ[ℂ] S) (a : ℂ)
    (hinter : ∀ v, A (endTargetAmbientAction Γplus T v) =
      -endTargetAmbientAction Γminus T v)
    (hAj : A.comp j = a • j)
    (hden : x + (Fintype.card I : ℂ) ≠ 0) :
    a = (x - (Fintype.card I : ℂ)) / (x + (Fintype.card I : ℂ)) := by
  let v : I → ℂ := Pi.single i 1
  have hjeval : ε (j v) = h := by
    have he := LinearMap.congr_fun hj v
    change ε (j v) = v i • h at he
    simpa [v] using he
  have hAjv : A (j v) = a • j v := by
    have he := LinearMap.congr_fun hAj v
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using he
  have hminus := symplectic_end_signed_ambient_transition
    i σ Γminus ε T x h hPminus hKminus hT v
  have hcoeff : ((x + (Fintype.card I : ℂ)) * a) • h =
      (x - (Fintype.card I : ℂ)) • h := by
    calc
      ((x + (Fintype.card I : ℂ)) * a) • h =
          ε (A ((x + (Fintype.card I : ℂ)) • j v)) := by
            simp only [map_smul, hAjv, hjeval, smul_smul]
      _ = ε (A (endTargetAmbientAction Γplus T v)) := by rw [hraise]
      _ = ε (-endTargetAmbientAction Γminus T v) :=
            congrArg ε (hinter v)
      _ = (x - (Fintype.card I : ℂ)) • h := by simpa [v] using hminus
  have heq : (x + (Fintype.card I : ℂ)) * a =
      x - (Fintype.card I : ℂ) :=
    (smul_left_inj (R := ℂ) (m := h) hh).mp hcoeff
  apply (eq_div_iff hden).2
  simpa only [mul_comm] using heq

/-- With the same compact-picture target vector on both sides, the direct
intertwining identity gives the opposite sign. In rank one this is the
standard normalized compact integral scalar `(1-x)/(1+x)`. The two
conventions differ by the fixed Weyl-identification sign allowed in
Lemma 3.7. -/
theorem symplectic_end_direct_scalar_of_intertwining
    (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γplus Γminus : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (ε : S →ₗ[ℂ] H) (T j : (I → ℂ) →ₗ[ℂ] S)
    (x : ℂ) (h : H) (hh : h ≠ 0)
    (hPminus : ∀ (Y : endLineStabilizer i) (s : S),
      ε (Γminus ⟨Y.val, Y.property.1⟩ s) =
        endNormalizedInducingAction i σ (-x) Y (ε s))
    (hKminus : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γminus ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hT : ε.comp T = endSourceEvaluation i h)
    (hj : ε.comp j = endSourceEvaluation i h)
    (hraise : ∀ v, endTargetAmbientAction Γplus T v =
      (x + (Fintype.card I : ℂ)) • j v)
    (B : S →ₗ[ℂ] S) (b : ℂ)
    (hinter : ∀ v, B (endTargetAmbientAction Γplus T v) =
      endTargetAmbientAction Γminus T v)
    (hBj : B.comp j = b • j)
    (hden : x + (Fintype.card I : ℂ) ≠ 0) :
    b = ((Fintype.card I : ℂ) - x) / (x + (Fintype.card I : ℂ)) := by
  have hneg : (-B).comp j = (-b) • j := by
    apply LinearMap.ext
    intro v
    have he := LinearMap.congr_fun hBj v
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, neg_smul] using congrArg Neg.neg he
  have hnegInter (v) : (-B) (endTargetAmbientAction Γplus T v) =
      -endTargetAmbientAction Γminus T v := by
    simpa only [LinearMap.neg_apply] using congrArg Neg.neg (hinter v)
  have hs := symplectic_end_normalized_scalar_of_intertwining
    i σ Γplus Γminus ε T j x h hh hPminus hKminus hT hj hraise
    (-B) (-b) hnegInter hneg hden
  have hs' := congrArg Neg.neg hs
  rw [neg_neg, ← neg_div, neg_sub] at hs'
  exact hs'

/-- The Lie action and the normalized parabolic evaluation give injectivity
on both compact multiplicities of the end operator whenever the transition
numerator and denominator are nonzero. -/
theorem symplectic_end_compact_multiplicities_injective
    (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γplus Γminus : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    {K : Type*} [Group K] (π : Representation ℂ K S)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ))
    (ε : S →ₗ[ℂ] H) (T : τ₀.IntertwiningMap π) (j : τ₁.IntertwiningMap π)
    (x : ℂ) (h : H) (hh : h ≠ 0)
    (hPminus : ∀ (Y : endLineStabilizer i) (s : S),
      ε (Γminus ⟨Y.val, Y.property.1⟩ s) =
        endNormalizedInducingAction i σ (-x) Y (ε s))
    (hKminus : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γminus ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hT : ε.comp T.toLinearMap = endSourceEvaluation i h)
    (hj : ε.comp j.toLinearMap = endSourceEvaluation i h)
    (hraise : ∀ v, endTargetAmbientAction Γplus T.toLinearMap v =
      (x + (Fintype.card I : ℂ)) • j v)
    (A : π.IntertwiningMap π)
    (hnormal : A.comp T = T)
    (hinter : ∀ v, A (endTargetAmbientAction Γplus T.toLinearMap v) =
      endTargetAmbientAction Γminus T.toLinearMap v)
    (hden : x + (Fintype.card I : ℂ) ≠ 0)
    (hnum : (Fintype.card I : ℂ) - x ≠ 0)
    (h₀ : Module.finrank ℂ (τ₀.IntertwiningMap π) = 1)
    (h₁ : Module.finrank ℂ (τ₁.IntertwiningMap π) = 1) :
    Function.Injective (IntertwiningMap.llcomp τ₀ π π A) ∧
      Function.Injective (IntertwiningMap.llcomp τ₁ π π A) := by
  have hne (L : (I → ℂ) →ₗ[ℂ] S) (hL : ε.comp L = endSourceEvaluation i h) : L ≠ 0 := by
    intro hz
    let v : I → ℂ := Pi.single i 1
    have he := LinearMap.congr_fun hL v
    have hzero : ε (L v) = 0 := by rw [hz, LinearMap.zero_apply, map_zero]
    change ε (L v) = v i • h at he
    rw [hzero, show v i = 1 from Pi.single_eq_same i 1, one_smul] at he
    exact hh he.symm
  have hTne : T ≠ 0 := fun hz ↦ hne _ hT (by rw [hz]; rfl)
  have hjne : j ≠ 0 := fun hz ↦ hne _ hj (by rw [hz]; rfl)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' j hjne).mp h₁ (A.comp j)
  have hscalar := symplectic_end_direct_scalar_of_intertwining i σ Γplus Γminus ε
    T.toLinearMap j.toLinearMap x h hh hPminus hKminus hT hj hraise A.toLinearMap c hinter
    (congrArg (fun f : τ₁.IntertwiningMap π ↦ f.toLinearMap) hc.symm) hden
  have hA₀ : A.comp T = (1 : ℂ) • T := by simpa only [one_smul] using hnormal
  constructor
  · exact SectionFour.compactPostcomp_injective_of_transition τ₀ π π A T T h₀ hTne hTne 1
      one_ne_zero hA₀
  · exact SectionFour.compactPostcomp_injective_of_transition τ₁ π π A j j h₁ hjne hjne c
      (hscalar.symm ▸ div_ne_zero hnum hden) hc.symm

end ClassicalFPP.SplitSymplecticEnd
