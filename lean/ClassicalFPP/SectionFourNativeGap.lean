import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum
import ClassicalFPP.SectionThreeClassicalCoroots
import ClassicalFPP.SymplecticSpectralGap
import ClassicalFPP.DominantCharacter

/-! A simple coroot outside the type C parallelepiped separates the actual
absolute coordinates, including zero at the end of the chamber. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

open Module

private theorem signed_coroot {I M N J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (R : RootPairing J ℂ M N) [R.IsRootSystem] [R.IsCrystallographic] (b : Basis I ℂ M)
    (hr : Set.range R.root = symplecticCoordinateRoots b) (i₀ : I)
    {α : J} {p q : I ⊕ I} (hne : p ≠ q)
    (he : R.root α = signedCoordinateVector b p - signedCoordinateVector b q) (z₀ : M) :
    let x := signedRealDiagonal fun i ↦ (b.repr z₀ i).re
    x p - x q = if p.swap = q then 2 * (R.coroot' α z₀).re else (R.coroot' α z₀).re := by
  let B := normalizedSymplecticInvariantForm R R.toInvariantForm b hr i₀
  have coord (z : M) (i : I) : B.form z (b i) = b.repr z i := by
    simp [B, normalizedSymplecticInvariantForm_apply, Finsupp.single_apply]
  have eq := congrArg Complex.re (SectionThree.invariant_coroot_pairing R B α z₀)
  rw [he, map_sub (B.form _), map_sub (B.form z₀)] at eq
  cases p with | _ i =>
    cases q with | _ j =>
      by_cases h : i = j
      · subst j
        simp [signedCoordinateVector, signedRealDiagonal, coord, Complex.mul_re] at eq hne ⊢ <;> linarith
      · simp [signedCoordinateVector, signedRealDiagonal, coord, h, Ne.symm h, Complex.mul_re] at eq ⊢; linarith

private theorem gap_of_adjacent_signed {I : Type*} (a v : I → ℝ)
    (hv : Function.Injective (signedRealDiagonal v))
    (ha : ∀ p q, signedRealDiagonal v p < signedRealDiagonal v q →
      signedRealDiagonal a p ≤ signedRealDiagonal a q)
    (p q : I ⊕ I)
    (hadj : ∀ t, signedRealDiagonal v t ≤ signedRealDiagonal v q ∨
      signedRealDiagonal v p ≤ signedRealDiagonal v t)
    (hwidth : (if p.swap = q then (2 : ℝ) else 1) <
      signedRealDiagonal a p - signedRealDiagonal a q) :
    ∃ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |a i|) ℓ h := by
  let x := signedRealDiagonal a
  let y := signedRealDiagonal v
  have opp (u : I → ℝ) (i : I ⊕ I) :
      signedRealDiagonal u i.swap = -signedRealDiagonal u i := by
    cases i <;> simp [signedRealDiagonal]
  have le (i j) (h : y i ≤ y j) : x i ≤ x j :=
    h.eq_or_lt.elim (fun e ↦ le_of_eq (congrArg x (hv e))) (ha i j)
  have split (i) : x i ≤ x q ∨ x p ≤ x i := (hadj i).imp (le _ _) (le _ _)
  have mem (i) : |x i| ∈ Set.range (fun k ↦ |a k|) := by
    cases i with | _ k => exact ⟨k, by simp [x, signedRealDiagonal]⟩
  have sep (t) (ht : t ∈ Set.range fun i ↦ |a i|) :
      (t ≤ x q ∨ x p ≤ t) ∧ (-t ≤ x q ∨ x p ≤ -t) := by
    obtain ⟨i, rfl⟩ := ht
    dsimp only
    rcases le_total 0 (a i) with h | h
    · rw [abs_of_nonneg h]
      exact ⟨split (.inl i), split (.inr i)⟩
    · rw [abs_of_nonpos h, neg_neg]
      exact ⟨split (.inr i), split (.inl i)⟩
  have hw : 1 < x p - x q := by split at hwidth <;> unfold x <;> linarith
  by_cases hq : 0 ≤ x q
  · exact ⟨x q, x p, hq, by linarith, (abs_of_pos (by linarith : 0 < x p)) ▸ mem p,
      fun t ht ↦ (sep t ht).1⟩
  by_cases hp : x p ≤ 0
  · refine ⟨-x p, -x q, neg_nonneg.mpr hp, by linarith, ?_, fun t ht ↦ ?_⟩
    · simpa only [abs_of_nonpos (by linarith : x q ≤ 0)] using mem q
    · rcases (sep t ht).2 with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hyq : y q < 0 := by
    by_contra! h
    have h' := le q.swap q (by rw [show y q.swap = -y q from opp v q]; linarith)
    rw [show x q.swap = -x q from opp a q] at h'
    linarith
  have hyp : 0 < y p := by
    by_contra! h
    have h' := le p p.swap (by rw [show y p.swap = -y p from opp v p]; linarith)
    rw [show x p.swap = -x p from opp a p] at h'
    linarith
  have e : p.swap = q := by
    apply hv
    have h₁ := hadj p.swap
    have h₂ := hadj q.swap
    rw [opp] at h₁ h₂ ⊢
    change signedRealDiagonal v q < 0 at hyq
    change 0 < signedRealDiagonal v p at hyp
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> linarith
  rw [if_pos e, ← e, opp] at hwidth
  refine ⟨0, x p, le_rfl, ?_, ?_, fun t ht ↦ ?_⟩
  · unfold x; linarith
  · simpa only [abs_of_pos (lt_of_not_ge hp)] using mem p
  · exact (sep t ht).1.imp_left fun h ↦ h.trans (le_of_not_ge hq)

/-- The simple root above the unit bound cannot be the sum of two
positive differences. Hence its signed endpoints are consecutive. -/
theorem native_absolute_gap {g I : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsKilling ℂ g] [Fintype I] [DecidableEq I]
    (C : PositiveCartan g) (b : Basis I ℂ (Module.Dual ℂ C.h))
    (hr : Set.range C.rootSystem.root = symplecticCoordinateRoots b) (i₀ : I)
    (Λ : C.DominantRealParameter) (hout : Λ.OutsideFPP) :
    (∀ i, (b.repr Λ.val.val i).im = 0) ∧
    ∃ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |(b.repr Λ.val.val i).re|) ℓ h := by
  let R := C.rootSystem
  have pair (α : C.h.root) : R.coroot' α Λ.val.val = (Λ.pairCoroot α : ℂ) := by
    let _ := RootPairing.IsValuedIn.trans C.rootSystem ℝ ℤ
    exact (C.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ Λ.val
      (C.realRootSystem.coroot α)).symm
  constructor
  · intro i
    obtain ⟨α, hα⟩ : ∃ α, R.root α = 2 • b i := by
      change 2 • b i ∈ Set.range C.rootSystem.root
      rw [hr]
      exact ⟨Sum.inl i, Sum.inr i, by simp, by simp [signedCoordinateVector, two_smul]⟩
    have h := pair α
    rw [complex_symplectic_long_corootFunctional R b hr α i hα] at h
    exact congrArg Complex.im h
  let v := fun i ↦ (b i C.positiveElement).re
  let y := signedRealDiagonal v
  let e := signedCoordinateVector b
  have root (p q) (h : p ≠ q) : ∃ β, R.root β = e p - e q := by
    change e p - e q ∈ Set.range C.rootSystem.root
    rw [hr]
    exact ⟨p, q, h, rfl⟩
  have ev (p q) (α : C.h.root) (he : R.root α = e p - e q) :
      (α.val C.positiveElement).re = y p - y q := by
    change (R.root α C.positiveElement).re = _
    rw [he]
    cases p <;> cases q <;> simp [e, y, v, signedCoordinateVector, signedRealDiagonal]
  have inj : Function.Injective y := by
    intro p q h
    by_contra hn
    obtain ⟨α, he⟩ := root p q hn
    exact C.regular α ((ev p q α he).trans (sub_eq_zero.mpr h))
  have pos (p q) (h : y q < y p) : ∃ β, R.root β = e p - e q ∧ C.rootBase.IsPos β := by
    obtain ⟨β, he⟩ := root p q (fun he ↦ h.ne (congrArg y he.symm))
    exact ⟨β, he, (C.rootBase_isPos_iff β).mpr ((ev p q β he).symm ▸ sub_pos.mpr h)⟩
  obtain ⟨α, hs, hd⟩ := hout
  obtain ⟨p, q, hn, he⟩ : R.root α ∈ symplecticCoordinateRoots b := by
    rw [← hr]
    exact ⟨α, rfl⟩
  refine gap_of_adjacent_signed (fun i ↦ (b.repr Λ.val.val i).re) v inj ?_ p q ?_ ?_
  · intro i j hij
    obtain ⟨β, hb, hβ⟩ := pos j i hij
    have hh := pairing_nonneg_of_positive R C.rootBase (x := Λ.val.val)
      (fun k hk ↦ by rw [pair, Complex.ofReal_re]; exact Λ.property k hk) hβ
    apply sub_nonneg.mp
    rw [signed_coroot R b hr i₀ (fun he ↦ hij.ne (congrArg y he.symm)) hb]
    split <;> linarith
  · intro t
    by_contra! ht
    obtain ⟨β, hb, hβ⟩ := pos p t ht.2
    obtain ⟨γ, hg, hγ⟩ := pos t q ht.1
    have hsum := C.rootBase.height_add (i := β) (j := γ) (k := α)
      (by rw [hb, hg, he]; unfold e; abel)
    have hone := RootPairing.Base.height_one_of_mem_support (b := C.rootBase) hs
    unfold RootPairing.Base.IsPos at hβ hγ
    omega
  · rw [signed_coroot R b hr i₀ hn he, pair, Complex.ofReal_re]
    split <;> linarith

end ClassicalFPP.SectionFour
