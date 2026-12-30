import AlgebraicFPP.Symplectic.ConjugateCompact
import AlgebraicFPP.Symplectic.UnitaryReverse
import ClassicalFPP.SectionThreeUnitaryGaps
import ClassicalFPP.RationalFiniteDual

/-! Compact highest weights under conjugation by the real structure of U(p,q). -/

noncomputable section

open WithConv ClassicalFPP.RationalComodule ClassicalFPP.UnitaryCompactCoordinates
open ClassicalFPP.UnitaryBlockDatum
open scoped ComplexConjugate TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

universe u
variable {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
local notation "B" => ℂ ⊗[ℝ] A₀
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

private theorem conjugated_eigen (τ : CompactType A₀) (γ : CoordinateConjugation B)
    (sep : AlgebraicPointsSeparate B) (u k : Points) (v : Fin τ.dim → ℂ) (r s : ℂ)
    (h : atPoint (u⁻¹ * γ.point (k⁻¹) * u).ofConv τ.action v = r • v)
    (hrs : s * conj r = 1) :
    atPoint k.ofConv (τ.conjugated γ sep).action
      (CompactType.vectorConjugation τ.dim (atPoint u.ofConv τ.action v)) =
      s • CompactType.vectorConjugation τ.dim (atPoint u.ofConv τ.action v) := by
  have hs := congrArg (atPoint u.ofConv τ.action) h
  rw [← atPoint_convMul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    atPoint_convMul, map_smul] at hs
  let w := CompactType.vectorConjugation τ.dim (atPoint u.ofConv τ.action v)
  have ht : atPoint (k⁻¹).ofConv (τ.conjugated γ sep).action w = conj r • w := by
    dsimp only [w]
    rw [τ.conjugated_atPoint, hs, map_smulₛₗ]
  have he := congrArg (atPoint k.ofConv (τ.conjugated γ sep).action) ht
  rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne, map_smul] at he
  change atPoint k.ofConv (τ.conjugated γ sep).action w = s • w
  calc
    _ = (s * conj r) • atPoint k.ofConv (τ.conjugated γ sep).action w := by
      rw [hrs, one_smul]
    _ = s • w := by rw [mul_smul, ← he]

variable {p q : ℕ}

theorem UnitaryBlockDatum.contragredient_involutive :
    Function.Involutive (contragredient (p := p) (q := q)) := by
  rintro ⟨a, b⟩
  simp [contragredient]

theorem UnitaryBlockDatum.contragredient_dominant {μ : UnitaryWeight p q}
    (hμ : μ.IsDominantIntegral) : (contragredient μ).IsDominantIntegral := by
  obtain ⟨mt,mb,it,ib⟩ := hμ
  refine ⟨fun i j h ↦ neg_le_neg (mt (Fin.rev_le_rev.mpr h)),
    fun i j h ↦ neg_le_neg (mb (Fin.rev_le_rev.mpr h)), ?_, ?_⟩
  · intro i
    obtain ⟨z, e⟩ := it i.rev
    exact ⟨-z, by simp [contragredient, e]⟩
  intro j
  obtain ⟨z, e⟩ := ib j.rev
  exact ⟨-z, by simp [contragredient, e]⟩

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]
    {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

theorem UnitaryMatrixCoordinates.conjugate_highest (sep : AlgebraicPointsSeparate B)
    {τ : CompactType A₀} {μ : UnitaryWeight p q} (hτ : C.compact.HasHighestWeight τ μ) :
    C.compact.HasHighestWeight (τ.conjugated F.conjugation.coordinate sep) (contragredient μ) := by
  obtain ⟨a,b,ha,hb,v,hv,hd,hu⟩ := hτ
  let γ := F.conjugation.coordinate
  obtain ⟨u,hu'⟩ := C.compact.points.surjective (flagReversal p, flagReversal q)
  let l := fun k : Points ↦ u⁻¹ * γ.point (k⁻¹) * u
  have hl (k : Points) : C.compact.points (l k) =
      (flagReversal p, flagReversal q)⁻¹ * C.compact.points (γ.point (k⁻¹)) *
        (flagReversal p, flagReversal q) := by
    dsimp only [l]
    rw [map_mul, map_mul, C.compact.points.map_inv u, hu']
  have hk (k : Points) :
      (C.compact.points (γ.point (k⁻¹))).1.val = (C.compact.points k).1.val.conjTranspose ∧
      (C.compact.points (γ.point (k⁻¹))).2.val = (C.compact.points k).2.val.conjTranspose := by
    have h := C.compactConjugation (k⁻¹)
    rw [C.compact.points.map_inv k] at h
    simpa only [Prod.fst_inv, Prod.snd_inv, ← Matrix.GeneralLinearGroup.coe_inv,
      inv_inv] using h
  refine ⟨fun i ↦ -a i.rev, fun i ↦ -b i.rev, fun i ↦ by simp [contragredient, ha],
    fun i ↦ by simp [contragredient, hb],
    CompactType.vectorConjugation τ.dim (atPoint u.ofConv τ.action v), ?_, ?_, ?_⟩
  · intro hz
    have h0 := (CompactType.vectorConjugation τ.dim).injective
      (hz.trans (map_zero (CompactType.vectorConjugation τ.dim)).symm)
    have h := congrArg (atPoint (u⁻¹).ofConv τ.action) h0
    rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne, map_zero] at h
    exact hv h
  · intro k t s ht hs
    have d := hd (l k) (reversedDiagonal t) (reversedDiagonal s)
      (by rw [hl]; exact reverse_diagonal (hk k).1 ht)
      (by rw [hl]; exact reverse_diagonal (hk k).2 hs)
    refine conjugated_eigen τ γ sep u k v _ _ d ?_
    rw [map_mul, mul_mul_mul_comm, reversed_character_cancel, reversed_character_cancel, mul_one]
  intro k ht hs
  have d := hu (l k) (by rw [hl]; exact reverse_unipotent (hk k).1 ht)
    (by rw [hl]; exact reverse_unipotent (hk k).2 hs)
  simpa only [one_smul] using conjugated_eigen τ γ sep u k v 1 1
    (d.trans (one_smul ℂ v).symm) (by simp)

end ClassicalFPP
