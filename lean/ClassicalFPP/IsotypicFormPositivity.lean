import ClassicalFPP.CompactOrthogonality
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.CompactBottomLayerMultiplicityAdjoint
import ClassicalFPP.ConnectedLieSubspaces
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace ClassicalFPP

variable {M V W : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ)
  (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (e : M ⊗[ℂ] V →ₗ[ℂ] W) (d : ℕ)
  (hfactor : ∀ m n v w,
    K (e (m ⊗ₜ[ℂ] v)) (e (n ⊗ₜ[ℂ] w)) = (B m n / (d : ℂ)) * H v w)

include hfactor

/-- The complete diagonal pairing in an orthonormal type basis is the sum of the
original multiplicity diagonal entries, divided by the original dimension. -/
theorem tensorEvaluation_diagonal_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (hv : ∀ i j, H (v i) (v j) = if i = j then 1 else 0) (m : ι → M) :
    K (e (∑ i, m i ⊗ₜ[ℂ] v i)) (e (∑ i, m i ⊗ₜ[ℂ] v i)) =
      ∑ i, B (m i) (m i) / (d : ℂ) := by
  classical
  simp only [map_sum, LinearMap.sum_apply, hfactor, hv]
  simp

/-- Positivity of the multiplicity form gives positivity on the complete isotypic
image, including arbitrary finite sums of type vectors. -/
theorem positive_on_tensorEvaluation_range [FiniteDimensional ℂ V]
    (hs : H.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < (H v v).re) (hd : 0 < d)
    (hB : ∀ m, m ≠ 0 → 0 < (B m m).re) :
    ∀ y ∈ LinearMap.range e, y ≠ 0 → 0 < (K y y).re := by
  classical
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore H hs hp
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let b := stdOrthonormalBasis ℂ V
  have hb (i j) : H (b i) (b j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  rintro y ⟨t, rfl⟩ hy
  obtain ⟨m, hm⟩ := TensorProduct.eq_repr_basis_right b.toBasis t
  have ht : ∑ i, m i ⊗ₜ[ℂ] b i = t := by
    rw [m.sum_fintype _ (by intro i; simp only [TensorProduct.zero_tmul])] at hm
    exact hm
  have hne : ∃ i, m i ≠ 0 := by
    by_contra! hz
    have ht0 : t = 0 := by simpa only [hz, TensorProduct.zero_tmul, Finset.sum_const_zero] using ht.symm
    exact hy (ht0 ▸ map_zero e)
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnonneg (i) : 0 ≤ (B (m i) (m i)).re / (d : ℝ) := by
    by_cases hi : m i = 0
    · simp only [hi, map_zero, LinearMap.zero_apply, Complex.zero_re, zero_div, le_refl]
    · exact (div_pos (hB _ hi) hdR).le
  obtain ⟨i, hi⟩ := hne
  have hsum : 0 < ∑ j, (B (m j) (m j)).re / (d : ℝ) :=
    Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨i, Finset.mem_univ _, div_pos (hB _ hi) hdR⟩
  rw [← ht, tensorEvaluation_diagonal_sum H B K e d hfactor b hb]
  simpa only [Complex.re_sum, Complex.div_natCast_re] using hsum

/-- Under injective isotypic evaluation, positivity on the full image is equivalent
to positivity of the original multiplicity form. -/
theorem positive_on_tensorEvaluation_range_iff [FiniteDimensional ℂ V] [Nontrivial V]
    (hs : H.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < (H v v).re) (hd : 0 < d)
    (he : Function.Injective e) :
    (∀ y ∈ LinearMap.range e, y ≠ 0 → 0 < (K y y).re) ↔
      ∀ m, m ≠ 0 → 0 < (B m m).re := by
  constructor
  · intro h m hm
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hHv : H v v ≠ 0 := fun hz ↦ (ne_of_gt (hp v hv)) (congrArg Complex.re hz)
    have ht : m ⊗ₜ[ℂ] v ≠ 0 := by
      intro hz
      have h := congrArg (LinearMap.tensorComponent (H v)) hz
      simp only [LinearMap.tensorComponent_tmul, map_zero] at h
      exact (smul_ne_zero hHv hm) h
    have hey : e (m ⊗ₜ[ℂ] v) ≠ 0 := fun h ↦ ht (he (h.trans (map_zero e).symm))
    have hpos := h _ ⟨m ⊗ₜ[ℂ] v, rfl⟩ hey
    have him : (H v v).im = 0 := Complex.conj_eq_iff_im.mp (hs.eq v v)
    rw [hfactor, Complex.mul_re, Complex.div_natCast_re, him, mul_zero, sub_zero] at hpos
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hd : 0 < (d : ℝ))).mp
      ((mul_pos_iff_of_pos_right (hp v hv)).mp hpos)
  · exact positive_on_tensorEvaluation_range H B K e d hfactor hs hp hd

end ClassicalFPP

namespace ClassicalFPP.ProperThetaStableParabolic

open TauCeti.Comodule ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local instance : FiniteDimensional ℂ (OT).V := inferInstanceAs (FiniteDimensional ℂ T.V)
local instance : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance : AddCommGroup (U) := TensorProduct.addCommGroup
local instance : TauCeti.Comodule ℂ B (QT) := cQT
local instance : TauCeti.Comodule ℂ B (U) := cU
local notation "M" => Hom ℂ B (QT) (U)
local instance : AddCommGroup (M) := Module.addCommMonoidToAddCommGroup ℂ
local notation "ev" => evaluation (A := B) («U» := (QT)) (V := (U))

/-- The original coefficient form on copies of the ACTUAL simple quotient is its
independently defined multiplicity trace form times the original quotient reference.
Simplicity is proved from the original connected pair, rather than assumed. -/
theorem compactBottomLayerLeviIsotypic_pairing
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible)
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (m n : M) (q r : QT) :
    (bS) ((ev) (m ⊗ₜ[ℂ] q)) ((ev) (n ⊗ₜ[ℂ] r)) =
      (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos m n /
        (Module.finrank ℂ (QT) : ℂ)) *
          Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q r := by
  exact Q.compactBottomLayerLeviMultiplicityForm_pairing hC hB Z T hreal φ bZ bT hpos
    (Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn hT hreal bT hpos) m n q r

/-- Positivity of the ORIGINAL form on the FULL actual Levi-isotypic image is
equivalent to positivity of the independently defined multiplicity trace form.
The original inducing form may be indefinite or degenerate. -/
theorem compactBottomLayerLeviIsotypic_positive_iff
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible)
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    (∀ a ∈ LinearMap.range (ev), a ≠ 0 → 0 < ((bS) a a).re) ↔
      ∀ m : M, m ≠ 0 →
        0 < (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos m m).re := by
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn hT hreal bT hpos
  letI : Nontrivial (QT) := hs.1
  have hsym : (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos).IsSymm := by
    unfold compactBottomLayerQuotientReferenceForm
    exact hermitianQuotientForm_symm bT.toForm _ _ bT.hermitian
  have hp : ∀ q : QT, q ≠ 0 →
      0 < (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q q).re := by
    unfold compactBottomLayerQuotientReferenceForm
    exact hermitianQuotientForm_positive bT.toForm _ _ hpos
  exact positive_on_tensorEvaluation_range_iff
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos)
    (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos)
    (bS) (ev) (Module.finrank ℂ (QT))
    (Q.compactBottomLayerLeviIsotypic_pairing hC hB Z T hreal φ bZ hconn hT bT hpos)
    hsym hp (Module.finrank_pos (R := ℂ) («M» := (QT))) (evaluation_injective hB hs)

end ClassicalFPP.ProperThetaStableParabolic
