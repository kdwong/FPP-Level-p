import ClassicalFPP.SectionSixRealAxes
import ClassicalFPP.SectionSixAxisForms

/-! The orbit of the first isotropic vector on the larger compact row. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}

namespace IntegralDatum
variable {s u ε δ n l : ℕ} {R : IntegralDatum} {D : CompactWeightData P}
  {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h)}
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {X : RationalAction κ α} {Z : RationalAction κ β}
  {v : Fin n → (Fin R.f → ℂ)}

local notation "L₀" => (fun i ↦ e (.inl i))
local notation "S₀" => (fun i ↦ e (.inr i))

open VectorIndex

private theorem perm_pair {ι : Type} [Fintype ι] {i j p q : ι}
    (h : i ≠ j) (h' : p ≠ q) : ∃ π : Equiv.Perm ι, π i = p ∧ π j = q := by
  let a := fun b : Bool ↦ if b then i else j
  let c := fun b : Bool ↦ if b then p else q
  have ha : Function.Injective a := by
    rintro (_ | _) (_ | _) <;> simp [a, h, Ne.symm h]
  have hc : Function.Injective c := by
    rintro (_ | _) (_ | _) <;> simp [c, h', Ne.symm h']
  obtain ⟨π, hπ⟩ := complete_axes ha hc
  exact ⟨π, hπ true, hπ false⟩

/-- A real orthogonal basis and the corresponding diagonal basis. -/
structure LargeRowAxes (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))
    (X : RationalAction κ α) (β : Representation ℂ K R.SmallSpace) (ε : ℕ) where
  B : RowBasis P (fun i ↦ e (.inl i)) ε X
  b : Basis (VectorIndex u ε) ℂ R.LargeSpace
  real : RealAxes B 0 b
  rotations : HasRotations α b (fun k ↦ β k = 1)
  form : OrthogonalForm α

namespace LargeRowAxes
variable (C : LargeRowAxes e X β ε)

theorem span
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (ord : RowOrder D.positiveElement (L₀)) (hε : ε ≤ 1)
    (k₀ : K) (hk₀ : α k₀ = 1) (S : Submodule ℂ R.LargeSpace)
    (hS : ∀ k, β k = 1 → ∀ neg,
      (C.B.oriented C.form hs ord (k₀ * k) neg (orientUnit neg)).leading 0 ∈ S) : ⊤ ≤ S := by
  rw [← C.b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change C.b i ∈ S
  by_cases hu : 0 < u
  · let i₀ : Fin u := ⟨0, hu⟩
    let x : VectorIndex u ε := .inl i₀
    let y : VectorIndex u ε := .inr (.inl i₀)
    have hne : x ≠ y := by simp [x, y]
    obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
      by_cases hi : i = x
      · exact ⟨y, hi ▸ hne⟩
      exact ⟨x, hi⟩
    obtain ⟨π, hπ, hπ'⟩ := perm_pair hne hij
    have hpol (t : Bool) : C.b i + Complex.I • reflectVector t (C.b j) ∈ S := by
      obtain ⟨k, neg, hk, hv, _⟩ := C.rotations.polarize (Equiv.refl _) (by omega) π (fun _ ↦ t)
      let B' := C.B.oriented C.form hs ord (k₀ * k) neg (orientUnit neg)
      have he : C.b i + Complex.I • reflectVector t (C.b j) = B'.leading 0 := by
        apply (compactEquiv α (k₀ * k)).injective
        change α (k₀ * k) _ = α (k₀ * k) _
        have hl := C.real.pair C.form hs ord (k₀ * k) neg i₀
        refine Eq.trans ?_ hl.symm
        rw [map_mul, hk₀, one_mul]
        have hx : π (.inl i₀) = i := hπ
        have hy : π (.inr (.inl i₀)) = j := hπ'
        simpa only [polar, Function.comp_apply, Equiv.refl_apply, hx, hy] using hv i₀
      rw [he]
      exact hS k hk neg
    have hsum := S.add_mem (hpol false) (hpol true)
    have hh : (2 : ℂ) • C.b i ∈ S := by
      rw [two_smul]
      simp only [reflectVector, Bool.false_eq_true, if_false, if_true, smul_neg] at hsum
      convert hsum using 1
      abel
    simpa only [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] using
      S.smul_mem (2 : ℂ)⁻¹ hh
  rcases i with i | i | i
  · have := i.isLt; omega
  · have := i.isLt; omega
  have he : 0 < ε := by have := i.isLt; omega
  have h := C.real.unpaired C.form hs ord (k₀ * 1) false he
  have hu' : 0 + u = 0 := by omega
  rw [hu', map_mul, hk₀, map_one, one_mul, Module.End.one_apply,
    show (⟨0, he⟩ : Fin ε) = i by omega] at h
  simp only [orientUnit, Bool.false_eq_true, if_false, Units.val_one, one_smul] at h
  rw [← h]
  exact hS 1 (map_one _) false

end LargeRowAxes
end IntegralDatum
end ClassicalFPP.SectionSix
