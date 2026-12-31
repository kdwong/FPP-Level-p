import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignedTorus
import AlgebraicFPP.PlaneOrientedPrefix
import AlgebraicFPP.PlanePrefixNorm

/-! Oriented compact coordinates preserve the dominant directions
and the absolute highest-weight entries of both rows. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix


variable {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (E : Basis (Fin r ⊕ Fin b) ℂ V) (s : PlaneSigns r b 0 1)

def axisFlips (s : PlaneSigns r b 0 1) : Fin r ⊕ Fin b → Bool :=
  Sum.elim s.top.flip s.bottom.flip

abbrev signedAxes := SpinTorus.orientedBasis (axisFlips s) E

theorem signedAxes_dual :
    (signedAxes E s).dualBasis = s.basis E.dualBasis := by
  apply DFunLike.ext
  intro i
  apply E.ext
  intro j
  have h := Basis.dualBasis_apply_self (signedAxes E s) i j
  rw [signedAxes,SpinTorus.orientedBasis_apply] at h
  rw [PlaneSigns.apply]
  have eq : s.units i = if axisFlips s i then -1 else 1 := by cases i <;> rfl
  rw [eq, Basis.dualBasis_apply_self]
  by_cases h₁ : i = j
  · subst j
    split at h <;> simp_all [signedAxes,Units.smul_def,neg_eq_iff_eq_neg]
  have h₂ := Ne.symm h₁
  split at h <;> simp_all [signedAxes,Units.smul_def]

variable (hr : r ≤ b)

theorem oriented_prefix {k : ℕ} (hk : k ≤ r) (i : Fin r ⊕ Fin b) :
    E.dualBasis i (pairedPrefix hr (signedAxes E s) k) =
      Sum.elim (OrientedPrefix.entry s.top k) (OrientedPrefix.entry s.bottom k) i := by
  have h : (signedAxes E s).dualBasis i (pairedPrefix hr (signedAxes E s) k) =
      Sum.elim (fun i : Fin r ↦ if i.val < k then 1 else 0)
        (fun i : Fin b ↦ if i.val < k then 1 else 0) i :=
    by cases i with
       | inl i => exact pairedPrefix_left hr _ k i
       | inr i => exact pairedPrefix_right hr _ hk i
  rw [signedAxes_dual,PlaneSigns.apply] at h
  cases i with
  | inl i =>
    simp only [PlaneSigns.units,Sum.elim_inl,RowSigns.unit] at h
    by_cases hi : i.val < k <;> cases hf : s.top.flip i <;>
      simpa [hi,hf,Units.smul_def,OrientedPrefix.entry,neg_eq_iff_eq_neg] using h
  | inr i =>
    simp only [PlaneSigns.units,Sum.elim_inr,RowSigns.unit] at h
    have hi : s.bottom.flip i ≠ true := fun h ↦ absurd (s.bottom.terminal i h).1 (by decide)
    simpa [hi,Units.smul_def,OrientedPrefix.entry] using h

theorem PlaneChamber.signed_dominant {k : ℕ} (hk : k ≤ r) {H : V} (h : PlaneChamber E H)
    {γ : Dual ℂ V}
    (hg : γ ∈ compactRowCoordinateRoots (Fin 0) (fun i ↦ E.dualBasis (.inl i)) ∪
      compactRowCoordinateRoots (Fin 1) (fun j ↦ E.dualBasis (.inr j)))
    (hneg : (γ H).re < 0) :
    (γ (pairedPrefix hr (signedAxes E s) k)).re ≤ 0 :=
  hg.elim
    (fun hl ↦ OrientedPrefix.dominant s.top _ (fun _ ↦ h.positive _) h.left
      (fun i ↦ oriented_prefix E s hr hk (.inl i)) hl hneg)
    (fun ht ↦ OrientedPrefix.dominant s.bottom _ (fun _ ↦ h.positive _) h.right
      (fun i ↦ oriented_prefix E s hr hk (.inr i)) ht hneg)

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  (e : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {χ : Dual ℂ D.h} {p : Fin r → ℕ} {q : Fin b → ℕ}

theorem planeRows_signed :
    PlaneRows (signedAxes e s).dualBasis p q χ ↔ PlaneRows e.dualBasis p q χ := by
  rw [signedAxes_dual]
  simp only [PlaneRows,PlaneSigns.repr,PlaneSigns.units,Sum.elim_inl,Sum.elim_inr,
    RowSigns.inverse_apply]
  exact and_congr (OrientedPrefix.signs s.top) (OrientedPrefix.signs s.bottom)

#print axioms PlaneChamber.signed_dominant
#print axioms planeRows_signed
end ClassicalFPP.SectionSeven
